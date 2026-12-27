import OMAReductions.R_arxiv_1908_05879_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction R1 of arxiv-1908.05879.R1.H2.R1.H2:
-- Separates all finite spiders of arbitrary degree at least 4 (H1, proved completely below)
-- from finite trees with at least two branch vertices (H2, the single open step).
-- Why H2 is strictly easier than the parent target:
-- 1. All single-branch-vertex trees (all spiders S(a_0, ..., a_{k-1}) of every degree k >= 4)
--    are permanently closed here, eliminating the entire degree >= 4 disjunct from the parent.
-- 2. The unique known tight example in R1.H2 (the 4-legged spider S(2, 2, 1, 1) with n = 7,
--    diam = 4, md = 4) is resolved in H1; every remaining tree in H2 has at least two branch
--    vertices and hence an internal bridge path between branch vertices.

namespace OMA.R_arxiv_1908_05879_R1_H2_R1_H2_R1

open OMA.S_arxiv_1908_05879 OMA.R_arxiv_1908_05879_R1 Finset

/-- Conjecture 2 for all finite spiders having a unique branch vertex of degree at least 4. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    {v : V | 3 ≤ (G.neighborSet v).ncard}.ncard = 1 →
    (∃ v : V, 4 ≤ (G.neighborSet v).ncard) →
    (∃ W : Finset V, IsMResolving G W) →
    ∃ W : Finset V, IsMResolving G W ∧ W.card + G.diam ≤ Fintype.card V + 1

/-- Remaining open case of R1.H2.R1.H2: finite trees with at least two branch vertices
(all spiders of every degree have been eliminated). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    2 ≤ {v : V | 3 ≤ (G.neighborSet v).ncard}.ncard →
    (∀ (m : ℕ) (B : Fin m → Finset V), (∀ i, (∃ u v : V, u ≠ v ∧ (B i).val.map (G.dist u) = (B i).val.map (G.dist v) ∧
      ∀ w : V, w ∉ B i → G.dist u w = G.dist v w)) →
      Pairwise (fun i j => Disjoint (B i) (B j)) → m + 1 < G.diam) →
    ∀ W : Finset V, IsMResolving G W →
    (∀ w ∈ W, ∃ u v : V, u ≠ v ∧ G.dist u w ≠ G.dist v w ∧
      (W.erase w).val.map (G.dist u) = (W.erase w).val.map (G.dist v)) →
    W.card + G.diam ≤ Fintype.card V + 1 ∨
    ∃ U : Finset V, IsMResolving G U ∧ U.card < W.card

section SpiderProof

private lemma count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (W : Finset α) (f : α → β) (k : β) :
    (W.val.map f).count k = (W.filter (fun w => f w = k)).card := by
  induction W using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.cons_val, Multiset.map_cons, Multiset.count_cons, ih, Finset.filter_cons]
    by_cases h : f a = k
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

private lemma sum_map_eq_sum {α : Type*} (W : Finset α) (f : α → ℕ) :
    (W.val.map f).sum = ∑ w ∈ W, f w := rfl

private lemma mem_map_iff_exists {α β : Type*} (W : Finset α) (f : α → β) (k : β) :
    k ∈ W.val.map f ↔ ∃ w ∈ W, f w = k := by
  simp [Multiset.mem_map]

private lemma multiset_max_eq_of_eq {m₁ m₂ : Multiset ℕ} (h : m₁ = m₂) {M₁ M₂ : ℕ}
    (h1_le : ∀ x ∈ m₁, x ≤ M₁) (h1_mem : M₁ ∈ m₁)
    (h2_le : ∀ x ∈ m₂, x ≤ M₂) (h2_mem : M₂ ∈ m₂) : M₁ = M₂ := by
  have hle1 : M₁ ≤ M₂ := h2_le M₁ (h ▸ h1_mem)
  have hle2 : M₂ ≤ M₁ := h1_le M₂ (h.symm ▸ h2_mem)
  omega

private lemma union_val_of_disj {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← Finset.disjUnion_eq_union s t h]; rfl

private lemma hsnd_takeUntil {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c z w : V}
    (hz : z ≠ c) (p : G.Walk c w) (hzp : z ∈ p.support) :
    (p.takeUntil z hzp).snd = p.snd := by
  cases p with
  | nil =>
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hzp
      exact False.elim (hz hzp)
  | @cons _ b _ hadj rest =>
      have hrest : z ∈ rest.support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hzp
        rcases hzp with rfl | hr
        · exact False.elim (hz rfl)
        · exact hr
      rw [SimpleGraph.Walk.takeUntil_cons hrest hz.symm hadj]
      simp

private lemma force_val_on_equal_len {V : Type*} [DecidableEq V]
    (N : Finset V) (a : V → ℕ) (S : V → Finset ℕ)
    (hinj : Set.InjOn S ↑N)
    (hsub : ∀ r ∈ N, S r ⊆ Finset.Icc 1 (a r))
    (x : V) (hx : x ∈ N) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 (a x))
    (hlen : ∀ y ∈ N, S y = T → a y = a x) :
    ∃ S' : V → Finset ℕ,
      Set.InjOn S' ↑N ∧
      (∀ r ∈ N, S' r ⊆ Finset.Icc 1 (a r)) ∧
      S' x = T ∧
      (∀ r ∈ N, S r ≠ T → r ≠ x → S' r = S r) := by
  classical
  by_cases hex : ∃ y ∈ N, S y = T
  · obtain ⟨y, hyN, hyT⟩ := hex
    by_cases hxy : y = x
    · rw [hxy] at hyT
      exact ⟨S, hinj, hsub, hyT, fun _ _ _ _ => rfl⟩
    · let S' : V → Finset ℕ := fun r => if r = x then T else if r = y then S x else S r
      refine ⟨S', ?_, ?_, ?_, ?_⟩
      · intro u hu v hv heq
        by_cases hux : u = x <;> by_cases hvx : v = x
        · exact hux.trans hvx.symm
        · rw [hux] at heq
          by_cases hvy : v = y
          · rw [hvy] at heq
            simp only [S', ↓reduceIte, hxy] at heq
            exact False.elim (hxy (hinj hyN hx (hyT.trans heq)))
          · simp only [S', ↓reduceIte, hvx, hvy] at heq
            exact False.elim (hvy (hinj hv hyN (heq.symm.trans hyT.symm)))
        · rw [hvx] at heq
          by_cases huy : u = y
          · rw [huy] at heq
            simp only [S', ↓reduceIte, hxy] at heq
            exact False.elim (hxy (hinj hyN hx (hyT.trans heq.symm)))
          · simp only [S', ↓reduceIte, hux, huy] at heq
            exact False.elim (huy (hinj hu hyN (heq.trans hyT.symm)))
        · by_cases huy : u = y <;> by_cases hvy : v = y
          · exact huy.trans hvy.symm
          · rw [huy] at heq
            simp only [S', hxy, hvx, ↓reduceIte, hvy] at heq
            exact False.elim (hvx (hinj hv hx heq.symm))
          · rw [hvy] at heq
            simp only [S', hux, hxy, ↓reduceIte, huy] at heq
            exact False.elim (hux (hinj hu hx heq))
          · simp only [S', hux, hvx, huy, hvy, ↓reduceIte] at heq
            exact hinj hu hv heq
      · intro r hr
        by_cases hrx : r = x
        · rw [hrx]; simp [S', hT]
        · by_cases hry : r = y
          · rw [hry]
            simp only [S', hxy, ↓reduceIte]
            rw [hlen y hyN hyT]
            exact hsub x hx
          · simp only [S', hrx, hry, ↓reduceIte]
            exact hsub r hr
      · simp [S']
      · intro r _ hne hrx
        have hry : r ≠ y := fun h => hne (h ▸ hyT)
        simp [S', hrx, hry]
  · push Not at hex
    let S' : V → Finset ℕ := Function.update S x T
    refine ⟨S', ?_, ?_, ?_, ?_⟩
    · intro u hu v hv heq
      by_cases hux : u = x <;> by_cases hvx : v = x
      · exact hux.trans hvx.symm
      · rw [hux] at heq
        simp only [S', Function.update_self, Function.update_of_ne hvx] at heq
        exact False.elim (hex v hv heq.symm)
      · rw [hvx] at heq
        simp only [S', Function.update_self, Function.update_of_ne hux] at heq
        exact False.elim (hex u hu heq)
      · simp only [S', Function.update_of_ne hux, Function.update_of_ne hvx] at heq
        exact hinj hu hv heq
    · intro r hr
      by_cases hrx : r = x
      · rw [hrx]; simp [S', hT]
      · simp [S', Function.update_of_ne hrx, hsub r hr]
    · simp [S']
    · intro r _ _ hrx
      simp [S', Function.update_of_ne hrx]

/-- Packaged geometric data for a finite spider of degree >= 4 with finite multiset dimension. -/
private structure SpiderData (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  hT : G.IsTree
  c : V
  N : Finset V
  hN_card : 4 ≤ N.card
  depth : V → ℕ
  hdepth_def : ∀ v, depth v = G.dist c v
  hdepth_zero_iff : ∀ v, depth v = 0 ↔ v = c
  hdepth_pos : ∀ {v}, v ≠ c → 1 ≤ depth v
  leg : V → V
  hleg_mem : ∀ {v}, v ≠ c → leg v ∈ N
  huniq_same_leg : ∀ d u v, u ≠ c → v ≠ c → leg u = leg v → depth u = d → depth v = d → u = v
  hdist_same_leg : ∀ {u v}, u ≠ c → v ≠ c → leg u = leg v →
    G.dist u v = (depth u - depth v) + (depth v - depth u)
  hdist_diff_leg : ∀ {u v}, u ≠ c → v ≠ c → leg u ≠ leg v → G.dist u v = depth u + depth v
  legSet : V → Finset V
  hmem_legSet : ∀ {r v}, v ∈ legSet r ↔ v ≠ c ∧ leg v = r
  a : V → ℕ
  ha_pos : ∀ {r}, r ∈ N → 1 ≤ a r
  hdepth_le_a : ∀ {r v}, v ∈ legSet r → depth v ≤ a r
  hexists_at_depth : ∀ {r}, r ∈ N → ∀ d, 1 ≤ d → d ≤ a r → ∃ v ∈ legSet r, depth v = d
  hcard_V : Fintype.card V = 1 + ∑ r ∈ N, a r
  r₀ : V
  hr₀N : r₀ ∈ N
  hr₀_max : ∀ r ∈ N, a r ≤ a r₀
  r₁ : V
  hr₁N' : r₁ ∈ N.erase r₀
  hr₁_max : ∀ r ∈ N.erase r₀, a r ≤ a r₁
  hdiam_le : G.diam ≤ a r₀ + a r₁
  S₀ : V → Finset ℕ
  hS₀_sub : ∀ r ∈ N, S₀ r ⊆ Finset.Icc 1 (a r)
  hS₀_inj : Set.InjOn S₀ ↑N
  ha₁_ge2 : 2 ≤ a r₁

private def W_of {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : SpiderData V G) (S : V → Finset ℕ) (c_in : Bool) : Finset V :=
  (if c_in then {D.c} else ∅) ∪ Finset.univ.filter (fun v => v ≠ D.c ∧ D.depth v ∈ S (D.leg v))

private lemma mem_W_of {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : SpiderData V G) (S : V → Finset ℕ) (c_in : Bool) (w : V) :
    w ∈ W_of D S c_in ↔ (w = D.c ∧ c_in = true) ∨ (w ≠ D.c ∧ D.depth w ∈ S (D.leg w)) := by
  cases c_in <;> simp [W_of]

private lemma W_of_inter_leg {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : SpiderData V G) (S : V → Finset ℕ) (c_in : Bool) {r : V} (hr : r ∈ D.N)
    (hSr : S r ⊆ Finset.Icc 1 (D.a r)) :
    (W_of D S c_in ∩ D.legSet r).image D.depth = S r ∧
    (W_of D S c_in ∩ D.legSet r).card = (S r).card := by
  have him : (W_of D S c_in ∩ D.legSet r).image D.depth = S r := by
    ext d
    simp only [Finset.mem_image, Finset.mem_inter, mem_W_of, D.hmem_legSet]
    constructor
    · rintro ⟨w, ⟨hwW, hwc, hlw⟩, rfl⟩
      rcases hwW with ⟨hwc', _⟩ | ⟨_, hdS⟩
      · exact False.elim (hwc hwc')
      · rw [hlw] at hdS; exact hdS
    · intro hd
      have hdI := Finset.mem_Icc.mp (hSr hd)
      obtain ⟨w, hwL, hdw⟩ := D.hexists_at_depth hr d hdI.1 hdI.2
      have hw' := D.hmem_legSet.mp hwL
      exact ⟨w, ⟨Or.inr ⟨hw'.1, by rw [hdw, hw'.2]; exact hd⟩, hw'⟩, hdw⟩
  have hinj : Set.InjOn D.depth ↑(W_of D S c_in ∩ D.legSet r) := fun u hu v hv hd =>
    D.huniq_same_leg (D.depth u) u v (D.hmem_legSet.mp (Finset.mem_inter.mp hu).2).1
      (D.hmem_legSet.mp (Finset.mem_inter.mp hv).2).1
      ((D.hmem_legSet.mp (Finset.mem_inter.mp hu).2).2.trans
       (D.hmem_legSet.mp (Finset.mem_inter.mp hv).2).2.symm) rfl hd.symm
  exact ⟨him, by rw [← Finset.card_image_of_injOn hinj, him]⟩

private lemma W_of_card {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : SpiderData V G) (S : V → Finset ℕ) (c_in : Bool)
    (hS : ∀ r ∈ D.N, S r ⊆ Finset.Icc 1 (D.a r)) :
    (W_of D S c_in).card = (if c_in then 1 else 0) + ∑ r ∈ D.N, (S r).card := by
  let legsPart := Finset.univ.filter (fun v => v ≠ D.c ∧ D.depth v ∈ S (D.leg v))
  have hdisj : Disjoint (if c_in then ({D.c} : Finset V) else ∅) legsPart := by
    cases c_in <;> simp [legsPart]
  have hlegs_eq : legsPart = D.N.biUnion (fun r => W_of D S c_in ∩ D.legSet r) := by
    ext v
    simp only [legsPart, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_biUnion, Finset.mem_inter, mem_W_of, D.hmem_legSet]
    constructor
    · rintro ⟨hvc, hd⟩
      exact ⟨D.leg v, D.hleg_mem hvc, Or.inr ⟨hvc, hd⟩, hvc, rfl⟩
    · rintro ⟨r, _, hwW, hvc, _⟩
      rcases hwW with ⟨hvc', _⟩ | ⟨_, hd⟩
      · exact False.elim (hvc hvc')
      · exact ⟨hvc, hd⟩
  have hdisjL : Set.PairwiseDisjoint (↑D.N : Set V) (fun r => W_of D S c_in ∩ D.legSet r) := by
    intro r₁ _ r₂ _ hne
    show Disjoint (W_of D S c_in ∩ D.legSet r₁) (W_of D S c_in ∩ D.legSet r₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((D.hmem_legSet.mp (Finset.mem_inter.mp hv1).2).2.symm.trans
               (D.hmem_legSet.mp (Finset.mem_inter.mp hv2).2).2)
  change ((if c_in then ({D.c} : Finset V) else ∅) ∪ legsPart).card = _
  rw [Finset.card_union_of_disjoint hdisj, hlegs_eq, Finset.card_biUnion hdisjL]
  have h1 : (if c_in then ({D.c} : Finset V) else ∅).card = if c_in then 1 else 0 := by
    cases c_in <;> simp
  rw [h1]
  congr 1
  exact Finset.sum_congr rfl fun r hr => (W_of_inter_leg D S c_in hr (hS r hr)).2

private lemma same_depth_sep {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : SpiderData V G) (S : V → Finset ℕ) (c_in : Bool)
    (hS : ∀ r ∈ D.N, S r ⊆ Finset.Icc 1 (D.a r))
    {u v : V} (huc : u ≠ D.c) (hvc : v ≠ D.c)
    (hd : D.depth u = D.depth v) (hleg : D.leg u ≠ D.leg v) (hSne : S (D.leg u) ≠ S (D.leg v)) :
    (W_of D S c_in).val.map (G.dist u) ≠ (W_of D S c_in).val.map (G.dist v) := by
  intro heq
  let d := D.depth u
  have hd_pos : 1 ≤ d := D.hdepth_pos huc
  let symD := (S (D.leg u) \ S (D.leg v)) ∪ (S (D.leg v) \ S (D.leg u))
  have hD_ne : symD.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hSne
    ext e
    have := Finset.ext_iff.mp h e
    simp only [symD, Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_or, not_and] at this
    tauto
  let emax := symD.max' hD_ne
  have hemax_mem : emax ∈ symD := Finset.max'_mem symD hD_ne
  have hemax_ge : ∀ e ∈ symD, e ≤ emax := fun e he => Finset.le_max' symD e he
  have haux : ∀ (x y : V), x ≠ D.c → y ≠ D.c → D.depth x = d → D.depth y = d → D.leg x ≠ D.leg y →
      emax ∈ S (D.leg x) → emax ∉ S (D.leg y) →
      (∀ e, (e ∈ S (D.leg x) ∧ e ∉ S (D.leg y)) ∨ (e ∈ S (D.leg y) ∧ e ∉ S (D.leg x)) → e ≤ emax) →
      (W_of D S c_in).val.map (G.dist x) ≠ (W_of D S c_in).val.map (G.dist y) := by
    intro x y hxc hyc hdx hdy hlxy hin hout htop hxy_eq
    have hcnt := congrArg (Multiset.count (d + emax)) hxy_eq
    rw [count_map_eq_card_filter, count_map_eq_card_filter] at hcnt
    have hemax_pos : 1 ≤ emax := (Finset.mem_Icc.mp (hS (D.leg x) (D.hleg_mem hxc) hin)).1
    have hemax_le : emax ≤ D.a (D.leg x) := (Finset.mem_Icc.mp (hS (D.leg x) (D.hleg_mem hxc) hin)).2
    obtain ⟨wstar, hwstarL, hdwstar⟩ := D.hexists_at_depth (D.hleg_mem hxc) emax hemax_pos hemax_le
    have hwstarW : wstar ∈ W_of D S c_in := (mem_W_of D S c_in wstar).mpr
      (Or.inr ⟨(D.hmem_legSet.mp hwstarL).1, by rw [hdwstar, (D.hmem_legSet.mp hwstarL).2]; exact hin⟩)
    let A := W_of D S c_in ∩ D.legSet (D.leg x)
    let B := W_of D S c_in ∩ D.legSet (D.leg y)
    let R := W_of D S c_in \ (D.legSet (D.leg x) ∪ D.legSet (D.leg y))
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro w hwA hwB
      exact hlxy ((D.hmem_legSet.mp (Finset.mem_inter.mp hwA).2).2.symm.trans
                  (D.hmem_legSet.mp (Finset.mem_inter.mp hwB).2).2)
    have hdisjR : Disjoint R (A ∪ B) := by
      rw [Finset.disjoint_left]
      intro w hwR hwAB
      simp only [R, A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hwR hwAB
      tauto
    have hW_eq : W_of D S c_in = R ∪ (A ∪ B) := by
      ext w; simp only [R, A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hFx_card : ((W_of D S c_in).filter (fun w => G.dist x w = d + emax)).card =
        (R.filter (fun w => G.dist x w = d + emax)).card +
        (A.filter (fun w => G.dist x w = d + emax)).card +
        (B.filter (fun w => G.dist x w = d + emax)).card := by
      conv_lhs => rw [hW_eq]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjR),
          Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjAB), add_assoc]
    have hFy_card : ((W_of D S c_in).filter (fun w => G.dist y w = d + emax)).card =
        (R.filter (fun w => G.dist y w = d + emax)).card +
        (A.filter (fun w => G.dist y w = d + emax)).card +
        (B.filter (fun w => G.dist y w = d + emax)).card := by
      conv_lhs => rw [hW_eq]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjR),
          Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjAB), add_assoc]
    have hR_eq : R.filter (fun w => G.dist x w = d + emax) = R.filter (fun w => G.dist y w = d + emax) := by
      refine Finset.filter_congr fun w hw => ?_
      have hw_not : w ∉ D.legSet (D.leg x) ∧ w ∉ D.legSet (D.leg y) := by
        simpa [R, Finset.mem_sdiff, Finset.mem_union] using (Finset.mem_sdiff.mp hw).2
      by_cases hwc : w = D.c
      · rw [hwc, SimpleGraph.dist_comm (u := x) (v := D.c), SimpleGraph.dist_comm (u := y) (v := D.c),
            ← D.hdepth_def, ← D.hdepth_def, hdx, hdy]
      · have hl1 : D.leg x ≠ D.leg w := fun h => hw_not.1 (D.hmem_legSet.mpr ⟨hwc, h.symm⟩)
        have hl2 : D.leg y ≠ D.leg w := fun h => hw_not.2 (D.hmem_legSet.mpr ⟨hwc, h.symm⟩)
        rw [D.hdist_diff_leg hxc hwc hl1, D.hdist_diff_leg hyc hwc hl2, hdx, hdy]
    have hcard_diag : ∀ (z : V) (hzc : z ≠ D.c) (hdz : D.depth z = d),
        ((W_of D S c_in ∩ D.legSet (D.leg z)).filter (fun w => G.dist z w = d + emax)).card =
        if 2 * d + emax ∈ S (D.leg z) then 1 else 0 := by
      intro z hzc hdz
      let Z := W_of D S c_in ∩ D.legSet (D.leg z)
      have hf : Z.filter (fun w => G.dist z w = d + emax) = Z.filter (fun w => D.depth w = 2 * d + emax) := by
        refine Finset.filter_congr fun w hw => ?_
        have hwL := (Finset.mem_inter.mp hw).2
        rw [D.hdist_same_leg hzc (D.hmem_legSet.mp hwL).1 (D.hmem_legSet.mp hwL).2.symm, hdz]
        omega
      change (Z.filter _).card = _
      rw [hf]
      have him := (W_of_inter_leg D S c_in (D.hleg_mem hzc) (hS (D.leg z) (D.hleg_mem hzc))).1
      by_cases hm : 2 * d + emax ∈ S (D.leg z)
      · rw [if_pos hm]
        rw [← him] at hm
        obtain ⟨w0, hw0Z, hdw0⟩ := Finset.mem_image.mp hm
        have hsing : Z.filter (fun w => D.depth w = 2 * d + emax) = {w0} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hwZ, hdw⟩
            exact D.huniq_same_leg (2 * d + emax) w w0
              (D.hmem_legSet.mp (Finset.mem_inter.mp hwZ).2).1
              (D.hmem_legSet.mp (Finset.mem_inter.mp hw0Z).2).1
              ((D.hmem_legSet.mp (Finset.mem_inter.mp hwZ).2).2.trans
               (D.hmem_legSet.mp (Finset.mem_inter.mp hw0Z).2).2.symm) hdw hdw0
          · rintro rfl; exact ⟨hw0Z, hdw0⟩
        rw [hsing, Finset.card_singleton]
      · rw [if_neg hm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hwZ hdw
        apply hm; rw [← him]; exact Finset.mem_image.mpr ⟨w, hwZ, hdw⟩
    have hAB_diag : (A.filter (fun w => G.dist x w = d + emax)).card =
                    (B.filter (fun w => G.dist y w = d + emax)).card := by
      rw [hcard_diag x hxc hdx, hcard_diag y hyc hdy]
      have hiff : 2 * d + emax ∈ S (D.leg x) ↔ 2 * d + emax ∈ S (D.leg y) := by
        constructor <;> intro h <;> by_contra hn
        · have := htop (2 * d + emax) (Or.inl ⟨h, hn⟩); omega
        · have := htop (2 * d + emax) (Or.inr ⟨h, hn⟩); omega
      simp only [hiff]
    have hBx0 : (B.filter (fun w => G.dist x w = d + emax)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hwB hdw
      have hwL := (Finset.mem_inter.mp hwB).2
      rw [D.hdist_diff_leg hxc (D.hmem_legSet.mp hwL).1
            (by rw [(D.hmem_legSet.mp hwL).2]; exact hlxy), hdx] at hdw
      have hdw_eq : D.depth w = emax := by omega
      have him := (W_of_inter_leg D S c_in (D.hleg_mem hyc) (hS (D.leg y) (D.hleg_mem hyc))).1
      exact hout (him ▸ Finset.mem_image.mpr ⟨w, hwB, hdw_eq⟩)
    have hAy1 : 1 ≤ (A.filter (fun w => G.dist y w = d + emax)).card := by
      refine Finset.card_pos.mpr ⟨wstar, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hwstarW, hwstarL⟩, ?_⟩⟩
      rw [D.hdist_diff_leg hyc (D.hmem_legSet.mp hwstarL).1
            (by rw [(D.hmem_legSet.mp hwstarL).2]; exact hlxy.symm), hdy, hdwstar]
    rw [hFx_card, hFy_card, hR_eq, hAB_diag, hBx0] at hcnt
    omega
  rcases Finset.mem_union.mp hemax_mem with hm | hm
  · exact haux u v huc hvc rfl hd.symm hleg (Finset.mem_sdiff.mp hm).1 (Finset.mem_sdiff.mp hm).2
      (fun e he => hemax_ge e (by
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨h1, h2⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨h1, h2⟩)))) heq
  · exact haux v u hvc huc hd.symm rfl hleg.symm (Finset.mem_sdiff.mp hm).1 (Finset.mem_sdiff.mp hm).2
      (fun e he => hemax_ge e (by
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨h1, h2⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨h1, h2⟩)))) heq.symm

private lemma spider_extract {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hT : G.IsTree)
    (hB1 : {v : V | 3 ≤ (G.neighborSet v).ncard}.ncard = 1)
    (hdeg4 : ∃ v : V, 4 ≤ (G.neighborSet v).ncard)
    (hM : ∃ W : Finset V, IsMResolving G W) :
    Nonempty (SpiderData V G) := by
  classical
  obtain ⟨c, hBc⟩ := Set.ncard_eq_one.mp hB1
  have hc_deg4 : 4 ≤ G.degree c := by
    obtain ⟨v, hv⟩ := hdeg4
    have hvmem : v ∈ {w : V | 3 ≤ (G.neighborSet w).ncard} := by
      show 3 ≤ (G.neighborSet v).ncard; omega
    rw [hBc, Set.mem_singleton_iff] at hvmem
    rw [← hvmem, degree_eq_ncard_neighborSet]
    exact hv
  have hother_deg : ∀ v : V, v ≠ c → G.degree v ≤ 2 := by
    intro v hv
    have hv_not : v ∉ {w : V | 3 ≤ (G.neighborSet w).ncard} := by
      rw [hBc]; simpa using hv
    simp only [Set.mem_ofPred_eq, not_le] at hv_not
    rw [degree_eq_ncard_neighborSet]
    omega
  let N : Finset V := G.neighborFinset c
  have hN_card : 4 ≤ N.card := hc_deg4
  let pathOf : ∀ v : V, G.Walk c v := fun v => Classical.choose (hT.existsUnique_path c v).exists
  have hpathOf : ∀ v : V, (pathOf v).IsPath := fun v =>
    Classical.choose_spec (hT.existsUnique_path c v).exists
  have hpathOf_uniq : ∀ {v : V} {p : G.Walk c v}, p.IsPath → p = pathOf v := fun hp =>
    (hT.existsUnique_path c _).unique hp (hpathOf _)
  let depth : V → ℕ := fun v => G.dist c v
  have hpathOf_len : ∀ v : V, (pathOf v).length = depth v := fun v =>
    (dist_eq_length_of_isPath hT (pathOf v) (hpathOf v)).symm
  have hdepth_zero_iff : ∀ v : V, depth v = 0 ↔ v = c := fun v => by
    rw [show depth v = G.dist c v from rfl, hT.connected.dist_eq_zero_iff, eq_comm]
  have hdepth_pos : ∀ {v : V}, v ≠ c → 1 ≤ depth v := by
    intro v hv
    have hne : depth v ≠ 0 := fun h => hv ((hdepth_zero_iff v).mp h)
    omega
  let leg : V → V := fun v => (pathOf v).snd
  have hleg_mem : ∀ {v : V}, v ≠ c → leg v ∈ N := by
    intro v hv
    exact (G.mem_neighborFinset c (leg v)).mpr ((pathOf v).adj_snd (SimpleGraph.Walk.not_nil_of_ne hv.symm))
  have hleg_of_mem_N : ∀ {r : V}, r ∈ N → leg r = r := by
    intro r hr
    have hadj : G.Adj c r := (G.mem_neighborFinset c r).mp hr
    have hp : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hadj SimpleGraph.Walk.nil).mpr
        ⟨SimpleGraph.Walk.IsPath.nil, by simp [hadj.ne]⟩
    have heq := hpathOf_uniq hp
    change (pathOf r).snd = r
    rw [← heq]; rfl
  have hdepth_of_mem_N : ∀ {r : V}, r ∈ N → depth r = 1 := fun hr =>
    SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset c _).mp hr)
  have hne_c_of_mem_N : ∀ {r : V}, r ∈ N → r ≠ c := fun hr =>
    ((G.mem_neighborFinset c _).mp hr).ne.symm
  have hleg_eq_of_mem_support : ∀ {v z : V}, z ≠ c → z ∈ (pathOf v).support → leg z = leg v := by
    intro v z hz_ne hz
    have htake : (pathOf v).takeUntil z hz = pathOf z := hpathOf_uniq ((hpathOf v).takeUntil hz)
    change (pathOf z).snd = (pathOf v).snd
    rw [← htake]
    exact hsnd_takeUntil hz_ne (pathOf v) hz
  have hleg_parent : ∀ {u' v : V}, G.Adj u' v → depth u' + 1 = depth v → u' ≠ c → leg u' = leg v := by
    intro u' v hadj hd hu'ne
    have hv_not : v ∉ (pathOf u').support := by
      intro hv
      have hle : G.dist c v ≤ ((pathOf u').takeUntil v hv).length := SimpleGraph.dist_le _
      have hlt : ((pathOf u').takeUntil v hv).length ≤ (pathOf u').length :=
        SimpleGraph.Walk.length_takeUntil_le_length _ _
      rw [hpathOf_len u'] at hlt
      change depth v ≤ _ at hle
      omega
    have hcat : ((pathOf u').concat hadj).IsPath := (hpathOf u').concat hv_not hadj
    have hpeq : pathOf v = (pathOf u').concat hadj := (hpathOf_uniq hcat).symm
    have hu'_supp : u' ∈ (pathOf v).support := by
      rw [hpeq]
      exact SimpleGraph.Walk.support_subset_support_concat (pathOf u') hadj (pathOf u').end_mem_support
    exact hleg_eq_of_mem_support hu'ne hu'_supp
  have huniq_same_leg : ∀ d : ℕ, ∀ u v : V, u ≠ c → v ≠ c → leg u = leg v →
      depth u = d → depth v = d → u = v := by
    intro d
    induction d with
    | zero =>
      intro u _ hu _ _ hdu _
      exact False.elim (hu ((hdepth_zero_iff u).mp hdu))
    | succ m ih =>
      cases m with
      | zero =>
        intro u v _ _ hleg hdu hdv
        have hau : u ∈ N := (G.mem_neighborFinset c u).mpr (SimpleGraph.dist_eq_one_iff_adj.mp hdu)
        have hav : v ∈ N := (G.mem_neighborFinset c v).mpr (SimpleGraph.dist_eq_one_iff_adj.mp hdv)
        rw [← hleg_of_mem_N hau, hleg, hleg_of_mem_N hav]
      | succ m =>
        intro u v hu hv hleg hdu hdv
        obtain ⟨u', hau', hdu'⟩ := exists_adj_dist_eq_pred hT hdu
        obtain ⟨v', hav', hdv'⟩ := exists_adj_dist_eq_pred hT hdv
        have hdu'_eq : depth u' = m + 1 := hdu'
        have hdv'_eq : depth v' = m + 1 := hdv'
        have hu'ne : u' ≠ c := fun h => by have := (hdepth_zero_iff u').mpr h; omega
        have hv'ne : v' ≠ c := fun h => by have := (hdepth_zero_iff v').mpr h; omega
        have hlu' : leg u' = leg u := hleg_parent hau' (by omega) hu'ne
        have hlv' : leg v' = leg v := hleg_parent hav' (by omega) hv'ne
        have huv' : u' = v' := ih u' v' hu'ne hv'ne (by rw [hlu', hlv', hleg]) hdu'_eq hdv'_eq
        rw [← huv'] at hav'
        obtain ⟨p, hap, hdp⟩ := exists_adj_dist_eq_pred hT hdu'
        have hdp_eq : depth p = m := hdp
        have hpu : p ≠ u := fun h => by rw [h] at hdp_eq; omega
        have hpv : p ≠ v := fun h => by rw [h] at hdp_eq; omega
        by_contra huv
        have hsub3 : ({p, u, v} : Finset V) ⊆ G.neighborFinset u' := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxp | hxu | hxv
          · rw [hxp]; exact (G.mem_neighborFinset u' p).mpr hap.symm
          · rw [hxu]; exact (G.mem_neighborFinset u' u).mpr hau'
          · rw [hxv]; exact (G.mem_neighborFinset u' v).mpr hav'
        have hcard3 : ({p, u, v} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hpu, hpv]),
              Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
        have hle2 : G.degree u' ≤ 2 := hother_deg u' hu'ne
        have hle := Finset.card_le_card hsub3
        rw [hcard3] at hle
        change 3 ≤ G.degree u' at hle
        omega
  have hdist_same_leg_le : ∀ k : ℕ, ∀ u v : V, u ≠ c → v ≠ c → leg u = leg v →
      depth v = depth u + k → G.dist u v = k := by
    intro k
    induction k with
    | zero =>
      intro u v hu hv hleg hd
      have heq : u = v := huniq_same_leg (depth u) u v hu hv hleg rfl (by omega)
      rw [heq, SimpleGraph.dist_self]
    | succ m ih =>
      intro u v hu hv hleg hd
      have hdv_pos : G.dist c v = (depth u + m) + 1 := by change depth v = _; omega
      obtain ⟨v', hav', hdv'⟩ := exists_adj_dist_eq_pred hT hdv_pos
      have hdv'_eq : depth v' = depth u + m := hdv'
      have hv'ne : v' ≠ c := fun h => by
        have := (hdepth_zero_iff v').mpr h
        have := hdepth_pos hu; omega
      have hlv' : leg v' = leg v := hleg_parent hav' (by omega) hv'ne
      have hduv' : G.dist u v' = m := ih u v' hu hv'ne (by rw [hlv', hleg]) hdv'_eq
      obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist u v'
      have hv_not_q : v ∉ q.support := by
        intro hvq
        have h1 : G.dist u v ≤ (q.takeUntil v hvq).length := SimpleGraph.dist_le _
        have h2 : (q.takeUntil v hvq).length ≤ q.length := SimpleGraph.Walk.length_takeUntil_le_length _ _
        have htri : G.dist c v ≤ G.dist c u + G.dist u v := hT.connected.dist_triangle
        change depth v ≤ depth u + G.dist u v at htri
        omega
      have hcat : (q.concat hav').IsPath := hq.concat hv_not_q hav'
      rw [dist_eq_length_of_isPath hT (q.concat hav') hcat, SimpleGraph.Walk.length_concat, hqlen, hduv']
  have hdist_same_leg : ∀ {u v : V}, u ≠ c → v ≠ c → leg u = leg v →
      G.dist u v = (depth u - depth v) + (depth v - depth u) := by
    intro u v hu hv hleg
    rcases le_total (depth u) (depth v) with hle | hle
    · have h := hdist_same_leg_le (depth v - depth u) u v hu hv hleg (by omega)
      omega
    · have h := hdist_same_leg_le (depth u - depth v) v u hv hu hleg.symm (by omega)
      rw [SimpleGraph.dist_comm] at h; omega
  have hdist_diff_leg : ∀ {u v : V}, u ≠ c → v ≠ c → leg u ≠ leg v →
      G.dist u v = depth u + depth v := by
    intro u v hu hv hleg
    have hp : ((pathOf u).reverse.append (pathOf v)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have h1 : (pathOf u).reverse.support.Nodup := (hpathOf u).reverse.support_nodup
      have h2 : (pathOf v).support.Nodup := (hpathOf v).support_nodup
      rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append]
      refine ⟨h1.sublist (List.dropLast_sublist _), h2, ?_⟩
      intro z hz1 z' hz2 hzz'
      rw [hzz'] at hz1
      have hz1' : z' ∈ (pathOf u).reverse.support := List.dropLast_subset _ hz1
      have hzu : z' ∈ (pathOf u).support := by simpa [SimpleGraph.Walk.support_reverse] using hz1'
      by_cases hzc : z' = c
      · rw [hzc] at hz1
        have hlast : (pathOf u).reverse.support.getLast (SimpleGraph.Walk.support_ne_nil _) = c :=
          SimpleGraph.Walk.getLast_support _
        have hcat := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil (pathOf u).reverse)
        rw [hlast] at hcat
        have hn := h1
        rw [← hcat, List.nodup_append] at hn
        exact hn.2.2 c hz1 c (List.mem_singleton_self c) rfl
      · exact hleg ((hleg_eq_of_mem_support hzc hzu).symm.trans (hleg_eq_of_mem_support hzc hz2))
    rw [dist_eq_length_of_isPath hT _ hp, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_reverse, hpathOf_len u, hpathOf_len v]
  let legSet : V → Finset V := fun r => Finset.univ.filter (fun v => v ≠ c ∧ leg v = r)
  have hmem_legSet : ∀ {r v : V}, v ∈ legSet r ↔ v ≠ c ∧ leg v = r := fun {_ _} => by simp [legSet]
  have hr_mem_legSet : ∀ {r : V}, r ∈ N → r ∈ legSet r := fun hr =>
    hmem_legSet.mpr ⟨hne_c_of_mem_N hr, hleg_of_mem_N hr⟩
  let a : V → ℕ := fun r => (legSet r).sup depth
  have ha_pos : ∀ {r : V}, r ∈ N → 1 ≤ a r := by
    intro r hr
    have hle : depth r ≤ a r := Finset.le_sup (f := depth) (hr_mem_legSet hr)
    rw [hdepth_of_mem_N hr] at hle; exact hle
  have hdepth_le_a : ∀ {r v : V}, v ∈ legSet r → depth v ≤ a r := fun hv => Finset.le_sup (f := depth) hv
  have hexists_at_depth : ∀ {r : V}, r ∈ N → ∀ d : ℕ, 1 ≤ d → d ≤ a r →
      ∃ v ∈ legSet r, depth v = d := by
    intro r hr d hd1 hda
    have hne : (legSet r).Nonempty := ⟨r, hr_mem_legSet hr⟩
    obtain ⟨vmax, hvmax, hmax_eq⟩ := Finset.exists_mem_eq_sup (legSet r) hne depth
    have hstep : ∀ k : ℕ, ∀ v : V, v ∈ legSet r → k < depth v →
        ∃ u ∈ legSet r, depth u = depth v - k := by
      intro k
      induction k with
      | zero => intro v hv _; exact ⟨v, hv, by simp⟩
      | succ m ih =>
        intro v hv hlt
        obtain ⟨u, hu, hdu⟩ := ih v hv (by omega)
        have hdu_pos : G.dist c u = (depth v - (m + 1)) + 1 := by change depth u = _; omega
        obtain ⟨u', hau', hdu'⟩ := exists_adj_dist_eq_pred hT hdu_pos
        have hdu'_eq : depth u' = depth v - (m + 1) := hdu'
        have hu'ne : u' ≠ c := fun h => by have := (hdepth_zero_iff u').mpr h; omega
        have hlu' : leg u' = leg u := hleg_parent hau' (by omega) hu'ne
        exact ⟨u', hmem_legSet.mpr ⟨hu'ne, hlu'.trans (hmem_legSet.mp hu).2⟩, hdu'_eq⟩
    have hmax_a : a r = depth vmax := hmax_eq
    have hlt : a r - d < depth vmax := by omega
    obtain ⟨u, hu, hdu⟩ := hstep (a r - d) vmax hvmax hlt
    exact ⟨u, hu, by omega⟩
  have hlegSet_card : ∀ {r : V}, r ∈ N → (legSet r).card = a r := by
    intro r hr
    have hbij : (legSet r).image depth = Finset.Icc 1 (a r) := by
      ext d; simp only [Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨hdepth_pos (hmem_legSet.mp hv).1, hdepth_le_a hv⟩
      · rintro ⟨hd1, hda⟩; exact hexists_at_depth hr d hd1 hda
    have hinj : Set.InjOn depth ↑(legSet r) := fun u hu v hv heq =>
      huniq_same_leg (depth u) u v (hmem_legSet.mp hu).1 (hmem_legSet.mp hv).1
        ((hmem_legSet.mp hu).2.trans (hmem_legSet.mp hv).2.symm) rfl heq.symm
    rw [← Finset.card_image_of_injOn hinj, hbij, Nat.card_Icc]; omega
  have hcard_V : Fintype.card V = 1 + ∑ r ∈ N, a r := by
    have hunion : (Finset.univ : Finset V) = insert c (N.biUnion legSet) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, hmem_legSet, true_iff]
      by_cases hvc : v = c
      · exact Or.inl hvc
      · exact Or.inr ⟨leg v, hleg_mem hvc, hvc, rfl⟩
    have hc_not : c ∉ N.biUnion legSet := by
      simp only [Finset.mem_biUnion, hmem_legSet, not_exists, not_and]
      intro r _ hne; exact False.elim (hne rfl)
    have hdisj : Set.PairwiseDisjoint (↑N : Set V) legSet := by
      intro r₁ _ r₂ _ hne
      show Disjoint (legSet r₁) (legSet r₂)
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact hne ((hmem_legSet.mp hv1).2.symm.trans (hmem_legSet.mp hv2).2)
    rw [← Finset.card_univ, hunion, Finset.card_insert_of_notMem hc_not,
        Finset.card_biUnion hdisj, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun r hr => hlegSet_card hr
  have hN_ne : N.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r₀, hr₀N, hr₀_max⟩ := Finset.exists_max_image N a hN_ne
  have hN'_ne : (N.erase r₀).Nonempty := by
    have : (N.erase r₀).card = N.card - 1 := Finset.card_erase_of_mem hr₀N
    exact Finset.card_pos.mp (by omega)
  obtain ⟨r₁, hr₁N', hr₁_max⟩ := Finset.exists_max_image (N.erase r₀) a hN'_ne
  have hdiam_le : G.diam ≤ a r₀ + a r₁ := by
    have : Nonempty V := hT.connected.nonempty
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    rw [← huv]
    by_cases huc : u = c
    · rw [huc]
      by_cases hvc : v = c
      · rw [hvc, SimpleGraph.dist_self]; omega
      · have hv := hdepth_le_a (hmem_legSet.mpr ⟨hvc, rfl⟩)
        have := hr₀_max (leg v) (hleg_mem hvc)
        change depth v ≤ a r₀ + a r₁; omega
    · by_cases hvc : v = c
      · rw [hvc, SimpleGraph.dist_comm]
        have hu := hdepth_le_a (hmem_legSet.mpr ⟨huc, rfl⟩)
        have := hr₀_max (leg u) (hleg_mem huc)
        change depth u ≤ a r₀ + a r₁; omega
      · by_cases hleg : leg u = leg v
        · rw [hdist_same_leg huc hvc hleg]
          have hu := hdepth_le_a (hmem_legSet.mpr ⟨huc, rfl⟩)
          have hv := hdepth_le_a (hmem_legSet.mpr ⟨hvc, rfl⟩)
          have := hr₀_max (leg u) (hleg_mem huc)
          have := hr₀_max (leg v) (hleg_mem hvc)
          omega
        · rw [hdist_diff_leg huc hvc hleg]
          have hu := hdepth_le_a (hmem_legSet.mpr ⟨huc, rfl⟩)
          have hv := hdepth_le_a (hmem_legSet.mpr ⟨hvc, rfl⟩)
          by_cases hu0 : leg u = r₀
          · have hv0 : leg v ≠ r₀ := fun h => hleg (hu0.trans h.symm)
            have hv1 := hr₁_max (leg v) (Finset.mem_erase.mpr ⟨hv0, hleg_mem hvc⟩)
            rw [hu0] at hu; omega
          · have hu1 := hr₁_max (leg u) (Finset.mem_erase.mpr ⟨hu0, hleg_mem huc⟩)
            have hv0 := hr₀_max (leg v) (hleg_mem hvc)
            omega
  obtain ⟨W₀, hW₀⟩ := hM
  let S₀ : V → Finset ℕ := fun r => (W₀ ∩ legSet r).image depth
  have hS₀_sub : ∀ r ∈ N, S₀ r ⊆ Finset.Icc 1 (a r) := by
    intro r _ d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hwL := (Finset.mem_inter.mp hw).2
    exact Finset.mem_Icc.mpr ⟨hdepth_pos (hmem_legSet.mp hwL).1, hdepth_le_a hwL⟩
  have hS₀_inj : Set.InjOn S₀ ↑N := by
    intro r hr r' hr' heq
    by_contra hne
    apply hW₀ r r' hne
    let A := W₀ ∩ legSet r
    let B := W₀ ∩ legSet r'
    let R := W₀ \ (legSet r ∪ legSet r')
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro w hwA hwB
      exact hne ((hmem_legSet.mp (Finset.mem_inter.mp hwA).2).2.symm.trans
                 (hmem_legSet.mp (Finset.mem_inter.mp hwB).2).2)
    have hW₀_eq : W₀ = R ∪ (A ∪ B) := by
      ext w; simp only [R, A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisjR : Disjoint R (A ∪ B) := by
      rw [Finset.disjoint_left]; intro w hwR hwAB
      simp only [R, A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hwR hwAB; tauto
    have hval : W₀.val = R.val + A.val + B.val := by
      rw [hW₀_eq, union_val_of_disj hdisjR, union_val_of_disj hdisjAB, add_assoc]
    rw [hval, Multiset.map_add, Multiset.map_add, Multiset.map_add, Multiset.map_add]
    have hR : R.val.map (G.dist r) = R.val.map (G.dist r') := by
      refine Multiset.map_congr rfl fun w hw => ?_
      have hwR : w ∈ R := hw
      have hw_not : w ∉ legSet r ∧ w ∉ legSet r' := by
        simpa [R, Finset.mem_sdiff, Finset.mem_union] using (Finset.mem_sdiff.mp hwR).2
      by_cases hwc : w = c
      · rw [hwc, SimpleGraph.dist_comm (u := r) (v := c), SimpleGraph.dist_comm (u := r') (v := c)]
        exact (hdepth_of_mem_N hr).trans (hdepth_of_mem_N hr').symm
      · have h1 : leg w ≠ r := fun h => hw_not.1 (hmem_legSet.mpr ⟨hwc, h⟩)
        have h2 : leg w ≠ r' := fun h => hw_not.2 (hmem_legSet.mpr ⟨hwc, h⟩)
        rw [hdist_diff_leg (hne_c_of_mem_N hr) hwc (by rw [hleg_of_mem_N hr]; exact h1.symm),
            hdist_diff_leg (hne_c_of_mem_N hr') hwc (by rw [hleg_of_mem_N hr']; exact h2.symm),
            hdepth_of_mem_N hr, hdepth_of_mem_N hr']
    have hdepth_val : A.val.map depth = B.val.map depth := by
      have hinjA : Set.InjOn depth ↑A := fun u hu v hv hd =>
        huniq_same_leg (depth u) u v (hmem_legSet.mp (Finset.mem_inter.mp hu).2).1
          (hmem_legSet.mp (Finset.mem_inter.mp hv).2).1
          ((hmem_legSet.mp (Finset.mem_inter.mp hu).2).2.trans
           (hmem_legSet.mp (Finset.mem_inter.mp hv).2).2.symm) rfl hd.symm
      have hinjB : Set.InjOn depth ↑B := fun u hu v hv hd =>
        huniq_same_leg (depth u) u v (hmem_legSet.mp (Finset.mem_inter.mp hu).2).1
          (hmem_legSet.mp (Finset.mem_inter.mp hv).2).1
          ((hmem_legSet.mp (Finset.mem_inter.mp hu).2).2.trans
           (hmem_legSet.mp (Finset.mem_inter.mp hv).2).2.symm) rfl hd.symm
      have hA : (A.image depth).val = A.val.map depth := Finset.image_val_of_injOn hinjA
      have hB : (B.image depth).val = B.val.map depth := Finset.image_val_of_injOn hinjB
      rw [← hA, ← hB]
      exact congrArg Finset.val heq
    have hAB1 : A.val.map (G.dist r) = B.val.map (G.dist r') := by
      have hA : A.val.map (G.dist r) = (A.val.map depth).map (fun d => d - 1) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun w hw => ?_
        have hwL := (Finset.mem_inter.mp (show w ∈ A from hw)).2
        rw [hdist_same_leg (hne_c_of_mem_N hr) (hmem_legSet.mp hwL).1
              ((hleg_of_mem_N hr).trans (hmem_legSet.mp hwL).2.symm),
            hdepth_of_mem_N hr]
        have := hdepth_pos (hmem_legSet.mp hwL).1
        simp only [Function.comp_apply]; omega
      have hB : B.val.map (G.dist r') = (B.val.map depth).map (fun d => d - 1) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun w hw => ?_
        have hwL := (Finset.mem_inter.mp (show w ∈ B from hw)).2
        rw [hdist_same_leg (hne_c_of_mem_N hr') (hmem_legSet.mp hwL).1
              ((hleg_of_mem_N hr').trans (hmem_legSet.mp hwL).2.symm),
            hdepth_of_mem_N hr']
        have := hdepth_pos (hmem_legSet.mp hwL).1
        simp only [Function.comp_apply]; omega
      rw [hA, hB, hdepth_val]
    have hAB2 : B.val.map (G.dist r) = A.val.map (G.dist r') := by
      have hB : B.val.map (G.dist r) = (B.val.map depth).map (fun d => 1 + d) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun w hw => ?_
        have hwL := (Finset.mem_inter.mp (show w ∈ B from hw)).2
        rw [hdist_diff_leg (hne_c_of_mem_N hr) (hmem_legSet.mp hwL).1
              (by rw [hleg_of_mem_N hr, (hmem_legSet.mp hwL).2]; exact hne),
            hdepth_of_mem_N hr]; rfl
      have hA : A.val.map (G.dist r') = (A.val.map depth).map (fun d => 1 + d) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun w hw => ?_
        have hwL := (Finset.mem_inter.mp (show w ∈ A from hw)).2
        rw [hdist_diff_leg (hne_c_of_mem_N hr') (hmem_legSet.mp hwL).1
              (by rw [hleg_of_mem_N hr', (hmem_legSet.mp hwL).2]; exact Ne.symm hne),
            hdepth_of_mem_N hr']; rfl
      rw [hB, hA, hdepth_val]
    rw [hR, hAB1, hAB2, add_assoc, add_comm (B.val.map (G.dist r')), ← add_assoc]
  have ha₁_ge2 : 2 ≤ a r₁ := by
    by_contra hlt
    have ha₁_le1 : a r₁ ≤ 1 := by omega
    have hsubP : (N.erase r₀).image S₀ ⊆ (Finset.Icc 1 1).powerset := by
      intro T hT
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hT
      rw [Finset.mem_powerset]
      have har : a r ≤ 1 := (hr₁_max r hr).trans ha₁_le1
      exact (hS₀_sub r (Finset.mem_erase.mp hr).2).trans (Finset.Icc_subset_Icc_right har)
    have hcard_im := Finset.card_image_of_injOn (hS₀_inj.mono (show (↑(N.erase r₀) : Set V) ⊆ ↑N from by
      intro r hr; exact Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp hr)).2))
    have hle := Finset.card_le_card hsubP
    rw [hcard_im, Finset.card_powerset, Nat.card_Icc, Finset.card_erase_of_mem hr₀N] at hle
    norm_num at hle
    omega
  exact ⟨⟨hT, c, N, hN_card, depth, fun _ => rfl, hdepth_zero_iff, hdepth_pos,
    leg, hleg_mem, huniq_same_leg, hdist_same_leg, hdist_diff_leg, legSet, hmem_legSet,
    a, ha_pos, hdepth_le_a, hexists_at_depth, hcard_V, r₀, hr₀N, hr₀_max, r₁, hr₁N', hr₁_max,
    hdiam_le, S₀, hS₀_sub, hS₀_inj, ha₁_ge2⟩⟩

private lemma spider_case1 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : SpiderData V G) (heq_top : D.a D.r₀ = D.a D.r₁) :
    ∃ W : Finset V, IsMResolving G W ∧ W.card + G.diam ≤ Fintype.card V + 1 := by
  have hr₁N : D.r₁ ∈ D.N := (Finset.mem_erase.mp D.hr₁N').2
  have hr₁_ne_r₀ : D.r₁ ≠ D.r₀ := (Finset.mem_erase.mp D.hr₁N').1
  let R := D.a D.r₀
  have hR2 : 2 ≤ R := by dsimp [R]; have := D.ha₁_ge2; omega
  have hlen_R : ∀ y ∈ D.N, ∀ T : Finset ℕ, R ∈ T → (∀ z ∈ T, z ≤ D.a y) → D.a y = R := by
    intro y hy T hRT hTz
    have h1 : R ≤ D.a y := hTz R hRT
    have h2 : D.a y ≤ R := D.hr₀_max y hy
    omega
  obtain ⟨S₁, hS₁_inj, hS₁_sub, hS₁_r₀, _⟩ :=
    force_val_on_equal_len D.N D.a D.S₀ D.hS₀_inj D.hS₀_sub D.r₀ D.hr₀N {R}
      (by intro z hz; simp only [Finset.mem_singleton] at hz; rw [hz]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      (fun y hy hyT => hlen_R y hy {R} (by simp) (fun z hz => (Finset.mem_Icc.mp (D.hS₀_sub y hy (hyT.symm ▸ hz))).2))
  have hne_1R_R : ({1, R} : Finset ℕ) ≠ {R} := by
    intro h
    have h1 : 1 ∈ ({R} : Finset ℕ) := h ▸ by simp
    simp only [Finset.mem_singleton] at h1; omega
  obtain ⟨S₂, hS₂_inj, hS₂_sub, hS₂_r₁, hS₂_pres⟩ :=
    force_val_on_equal_len D.N D.a S₁ hS₁_inj hS₁_sub D.r₁ hr₁N {1, R}
      (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun y hy hyT => by
        have := hlen_R y hy {1, R} (by simp) (fun z hz => (Finset.mem_Icc.mp (hS₁_sub y hy (hyT.symm ▸ hz))).2)
        omega)
  have hS₂_r₀ : S₂ D.r₀ = {R} := by
    rw [hS₂_pres D.r₀ D.hr₀N (by rw [hS₁_r₀]; exact hne_1R_R.symm) hr₁_ne_r₀.symm, hS₁_r₀]
  have hN2_ne : ((D.N.erase D.r₀).erase D.r₁).Nonempty := by
    have h1 : ((D.N.erase D.r₀).erase D.r₁).card = D.N.card - 2 := by
      rw [Finset.card_erase_of_mem D.hr₁N', Finset.card_erase_of_mem D.hr₀N]; omega
    have := D.hN_card
    exact Finset.card_pos.mp (by omega)
  obtain ⟨r₂_pick, hr₂_pick⟩ := hN2_ne
  have hr₂_pick_N : r₂_pick ∈ D.N := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₂_pick).2).2
  have hr₂_pick_ne1 : r₂_pick ≠ D.r₁ := (Finset.mem_erase.mp hr₂_pick).1
  have hr₂_pick_ne0 : r₂_pick ≠ D.r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₂_pick).2).1
  have hex_S : ∃ S : V → Finset ℕ, Set.InjOn S ↑D.N ∧ (∀ r ∈ D.N, S r ⊆ Finset.Icc 1 (D.a r)) ∧
      S D.r₀ = {R} ∧ S D.r₁ = {1, R} ∧ ∃ r₂ ∈ D.N, r₂ ≠ D.r₀ ∧ r₂ ≠ D.r₁ ∧ S r₂ = ∅ := by
    by_cases h0 : ∃ y ∈ D.N, S₂ y = ∅
    · obtain ⟨y, hyN, hy0⟩ := h0
      have hy0_ne0 : y ≠ D.r₀ := fun h => by rw [h, hS₂_r₀] at hy0; simp at hy0
      have hy0_ne1 : y ≠ D.r₁ := fun h => by rw [h, hS₂_r₁] at hy0; simp at hy0
      exact ⟨S₂, hS₂_inj, hS₂_sub, hS₂_r₀, hS₂_r₁, y, hyN, hy0_ne0, hy0_ne1, hy0⟩
    · push Not at h0
      let S := Function.update S₂ r₂_pick ∅
      refine ⟨S, ?_, ?_, ?_, ?_, r₂_pick, hr₂_pick_N, hr₂_pick_ne0, hr₂_pick_ne1, by simp [S]⟩
      · intro u hu v hv heq
        by_cases hu2 : u = r₂_pick <;> by_cases hv2 : v = r₂_pick
        · exact hu2.trans hv2.symm
        · rw [hu2] at heq; simp only [S, Function.update_self, Function.update_of_ne hv2] at heq
          exact False.elim ((Finset.nonempty_iff_ne_empty.mp (h0 v hv)) heq.symm)
        · rw [hv2] at heq; simp only [S, Function.update_self, Function.update_of_ne hu2] at heq
          exact False.elim ((Finset.nonempty_iff_ne_empty.mp (h0 u hu)) heq)
        · simp only [S, Function.update_of_ne hu2, Function.update_of_ne hv2] at heq
          exact hS₂_inj hu hv heq
      · intro r hr
        by_cases hr2 : r = r₂_pick
        · rw [hr2]; simp [S]
        · simp [S, Function.update_of_ne hr2, hS₂_sub r hr]
      · simp [S, Function.update_of_ne hr₂_pick_ne0.symm, hS₂_r₀]
      · simp [S, Function.update_of_ne hr₂_pick_ne1.symm, hS₂_r₁]
  obtain ⟨S, hS_inj, hS_sub, hS_r₀, hS_r₁, r₂, hr₂N, hr₂_ne0, hr₂_ne1, hS_r₂⟩ := hex_S
  let W := W_of D S false
  refine ⟨W, ?_, ?_⟩
  · obtain ⟨w₀, hw₀L, hdw₀⟩ := D.hexists_at_depth D.hr₀N R (by omega) le_rfl
    obtain ⟨w₁, hw₁L, hdw₁⟩ := D.hexists_at_depth hr₁N R (by omega) (by omega)
    have hw₀W : w₀ ∈ W := (mem_W_of D S false w₀).mpr
      (Or.inr ⟨(D.hmem_legSet.mp hw₀L).1, by rw [hdw₀, (D.hmem_legSet.mp hw₀L).2, hS_r₀]; simp⟩)
    have hw₁W : w₁ ∈ W := (mem_W_of D S false w₁).mpr
      (Or.inr ⟨(D.hmem_legSet.mp hw₁L).1, by rw [hdw₁, (D.hmem_legSet.mp hw₁L).2, hS_r₁]; simp⟩)
    have hmax : ∀ u : V, (∀ x ∈ W.val.map (G.dist u), x ≤ R + D.depth u) ∧
        R + D.depth u ∈ W.val.map (G.dist u) := by
      intro u
      constructor
      · intro x hx
        obtain ⟨w, hwW, rfl⟩ := (mem_map_iff_exists W (G.dist u) x).mp hx
        have htri : G.dist u w ≤ G.dist u D.c + G.dist D.c w := D.hT.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := u) (v := D.c), ← D.hdepth_def, ← D.hdepth_def] at htri
        have hw_ne : w ≠ D.c := by
          rcases (mem_W_of D S false w).mp hwW with ⟨_, h⟩ | ⟨hne, _⟩
          · simp at h
          · exact hne
        have hdw_le : D.depth w ≤ R :=
          (D.hdepth_le_a (D.hmem_legSet.mpr ⟨hw_ne, rfl⟩)).trans (D.hr₀_max (D.leg w) (D.hleg_mem hw_ne))
        omega
      · rw [mem_map_iff_exists]
        by_cases huc : u = D.c
        · rw [huc]
          refine ⟨w₀, hw₀W, ?_⟩
          rw [← D.hdepth_def, hdw₀, (D.hdepth_zero_iff D.c).mpr rfl]; omega
        · by_cases hlu0 : D.leg u = D.r₀
          · refine ⟨w₁, hw₁W, ?_⟩
            rw [D.hdist_diff_leg huc (D.hmem_legSet.mp hw₁L).1
                  (by rw [hlu0, (D.hmem_legSet.mp hw₁L).2]; exact hr₁_ne_r₀.symm), hdw₁]; omega
          · refine ⟨w₀, hw₀W, ?_⟩
            rw [D.hdist_diff_leg huc (D.hmem_legSet.mp hw₀L).1
                  (by rw [(D.hmem_legSet.mp hw₀L).2]; exact hlu0), hdw₀]; omega
    intro u v huv heq
    have hduv : D.depth u = D.depth v := by
      have := multiset_max_eq_of_eq heq (hmax u).1 (hmax u).2 (hmax v).1 (hmax v).2
      omega
    by_cases huc : u = D.c
    · have hvc : v = D.c := (D.hdepth_zero_iff v).mp (by rw [← hduv, huc]; exact (D.hdepth_zero_iff D.c).mpr rfl)
      exact huv (huc.trans hvc.symm)
    · have hvc : v ≠ D.c := fun h => huc ((D.hdepth_zero_iff u).mp (hduv.trans ((D.hdepth_zero_iff v).mpr h)))
      by_cases hleg : D.leg u = D.leg v
      · exact huv (D.huniq_same_leg (D.depth u) u v huc hvc hleg rfl hduv.symm)
      · exact same_depth_sep D S false hS_sub huc hvc hduv hleg
          (fun h => hleg (hS_inj (D.hleg_mem huc) (D.hleg_mem hvc) h)) heq
  · rw [W_of_card D S false hS_sub, D.hcard_V]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hcard_le : ∀ r ∈ D.N, (S r).card ≤ D.a r := fun r hr => by
      have h := Finset.card_le_card (hS_sub r hr)
      rw [Nat.card_Icc] at h
      have := D.ha_pos hr; omega
    have h2 : r₂ ∈ (D.N.erase D.r₀).erase D.r₁ :=
      Finset.mem_erase.mpr ⟨hr₂_ne1, Finset.mem_erase.mpr ⟨hr₂_ne0, hr₂N⟩⟩
    have hsum_split : ∑ r ∈ D.N, (S r).card + (D.a D.r₀ + D.a D.r₁) ≤ (∑ r ∈ D.N, D.a r) + 2 := by
      rw [← Finset.add_sum_erase D.N (fun r => (S r).card) D.hr₀N,
          ← Finset.add_sum_erase (D.N.erase D.r₀) (fun r => (S r).card) D.hr₁N',
          ← Finset.add_sum_erase ((D.N.erase D.r₀).erase D.r₁) (fun r => (S r).card) h2]
      rw [← Finset.add_sum_erase D.N D.a D.hr₀N,
          ← Finset.add_sum_erase (D.N.erase D.r₀) D.a D.hr₁N',
          ← Finset.add_sum_erase ((D.N.erase D.r₀).erase D.r₁) D.a h2]
      have hrest : ∑ r ∈ ((D.N.erase D.r₀).erase D.r₁).erase r₂, (S r).card ≤
          ∑ r ∈ ((D.N.erase D.r₀).erase D.r₁).erase r₂, D.a r :=
        Finset.sum_le_sum fun r hr => hcard_le r
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).2
      have hSr0 : (S D.r₀).card = 1 := by rw [hS_r₀, Finset.card_singleton]
      have hSr1 : (S D.r₁).card = 2 := by
        rw [hS_r₁, Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      have hSr2 : (S r₂).card = 0 := by rw [hS_r₂, Finset.card_empty]
      have har2 : 1 ≤ D.a r₂ := D.ha_pos hr₂N
      omega
    have := D.hdiam_le
    omega

private lemma spider_case2_build_S {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : SpiderData V G) :
    ∃ S : V → Finset ℕ,
      Set.InjOn S ↑(D.N.erase D.r₀) ∧
      (∀ r ∈ D.N.erase D.r₀, S r ⊆ Finset.Icc 1 (D.a r)) ∧
      (∃ m ∈ D.N.erase D.r₀, S m = {1}) ∧
      ∑ r ∈ D.N.erase D.r₀, (S r).card ≤ ∑ r ∈ (D.N.erase D.r₀).erase D.r₁, D.a r := by
  let N' := D.N.erase D.r₀
  have hN'_card : 3 ≤ N'.card := by
    rw [show N' = D.N.erase D.r₀ from rfl, Finset.card_erase_of_mem D.hr₀N]; have := D.hN_card; omega
  have hS₀_inj' : Set.InjOn D.S₀ ↑N' := D.hS₀_inj.mono (fun _ hr => (Finset.mem_erase.mp hr).2)
  have hS₀_sub' : ∀ r ∈ N', D.S₀ r ⊆ Finset.Icc 1 (D.a r) := fun r hr => D.hS₀_sub r (Finset.mem_erase.mp hr).2
  have hcard_le_of_sub : ∀ (F : V → Finset ℕ), (∀ r ∈ N', F r ⊆ Finset.Icc 1 (D.a r)) →
      ∀ r ∈ N', (F r).card ≤ D.a r := fun F hF r hr => by
    have h := Finset.card_le_card (hF r hr)
    rw [Nat.card_Icc] at h
    have := D.ha_pos (Finset.mem_erase.mp hr).2; omega
  have hN'1_card : 2 ≤ (N'.erase D.r₁).card := by
    rw [Finset.card_erase_of_mem (show D.r₁ ∈ N' from D.hr₁N')]; omega
  obtain ⟨r₂, hr₂⟩ := Finset.card_pos.mp (by omega : 0 < (N'.erase D.r₁).card)
  have hr₂N' : r₂ ∈ N' := (Finset.mem_erase.mp hr₂).2
  have hr₂_ne1 : r₂ ≠ D.r₁ := (Finset.mem_erase.mp hr₂).1
  have hensure_one : ∀ (F : V → Finset ℕ), Set.InjOn F ↑N' →
      (∀ r ∈ N', F r ⊆ Finset.Icc 1 (D.a r)) →
      ∀ (x : V), x ∈ N' → F x ≠ {1} → ∀ (y : V), y ∈ N' → y ≠ x →
      ∃ F' : V → Finset ℕ, Set.InjOn F' ↑N' ∧ (∀ r ∈ N', F' r ⊆ Finset.Icc 1 (D.a r)) ∧
        F' x = F x ∧ ∃ m ∈ N', F' m = {1} := by
    intro F hFinj hFsub x _ _ y hy hyx
    by_cases h1 : ∃ m ∈ N', F m = {1}
    · exact ⟨F, hFinj, hFsub, rfl, h1⟩
    · push Not at h1
      let F' := Function.update F y {1}
      refine ⟨F', ?_, ?_, by simp [F', Function.update_of_ne hyx.symm], y, hy, by simp [F']⟩
      · intro u hu v hv heq
        by_cases huy : u = y <;> by_cases hvy : v = y
        · exact huy.trans hvy.symm
        · rw [huy] at heq; simp only [F', Function.update_self, Function.update_of_ne hvy] at heq
          exact False.elim (h1 v hv heq.symm)
        · rw [hvy] at heq; simp only [F', Function.update_self, Function.update_of_ne huy] at heq
          exact False.elim (h1 u hu heq)
        · simp only [F', Function.update_of_ne huy, Function.update_of_ne hvy] at heq
          exact hFinj hu hv heq
      · intro r hr
        by_cases hry : r = y
        · rw [hry]
          have har : 1 ≤ D.a y := D.ha_pos (Finset.mem_erase.mp hy).2
          intro z hz; simp only [F', Function.update_self, Finset.mem_singleton] at hz
          rw [hz]; exact Finset.mem_Icc.mpr ⟨le_rfl, har⟩
        · simp [F', Function.update_of_ne hry, hFsub r hr]
  by_cases h0 : ∃ j ∈ N', D.S₀ j = ∅
  · obtain ⟨j, hjN', hj0⟩ := h0
    by_cases hj1 : j = D.r₁
    · rw [hj1] at hj0
      obtain ⟨S, hSinj, hSsub, hSr₁, hm⟩ := hensure_one D.S₀ hS₀_inj' hS₀_sub' D.r₁ D.hr₁N'
        (by rw [hj0]; simp) r₂ hr₂N' hr₂_ne1
      refine ⟨S, hSinj, hSsub, hm, ?_⟩
      rw [← Finset.add_sum_erase N' (fun r => (S r).card) D.hr₁N', hSr₁, hj0, Finset.card_empty, zero_add]
      exact Finset.sum_le_sum fun r hr => hcard_le_of_sub S hSsub r (Finset.mem_erase.mp hr).2
    · have hcard3 : 1 ≤ ((N'.erase D.r₁).erase j).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj1, hjN'⟩)]; omega
      obtain ⟨r₃, hr₃⟩ := Finset.card_pos.mp hcard3
      have hr₃_nej : r₃ ≠ j := (Finset.mem_erase.mp hr₃).1
      have hr₃N' : r₃ ∈ N' := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₃).2).2
      obtain ⟨S₁, hS₁inj, hS₁sub, hS₁j, m, hmN', hS₁m⟩ :=
        hensure_one D.S₀ hS₀_inj' hS₀_sub' j hjN' (by rw [hj0]; simp) r₃ hr₃N' hr₃_nej
      rw [hj0] at hS₁j
      by_cases hm1 : m = D.r₁
      · rw [hm1] at hS₁m
        refine ⟨S₁, hS₁inj, hS₁sub, ⟨D.r₁, D.hr₁N', hS₁m⟩, ?_⟩
        rw [← Finset.add_sum_erase N' (fun r => (S₁ r).card) D.hr₁N',
            ← Finset.add_sum_erase (N'.erase D.r₁) (fun r => (S₁ r).card) (Finset.mem_erase.mpr ⟨hj1, hjN'⟩),
            ← Finset.add_sum_erase (N'.erase D.r₁) D.a (Finset.mem_erase.mpr ⟨hj1, hjN'⟩),
            hS₁m, hS₁j, Finset.card_singleton, Finset.card_empty]
        have hrest : ∑ r ∈ (N'.erase D.r₁).erase j, (S₁ r).card ≤ ∑ r ∈ (N'.erase D.r₁).erase j, D.a r :=
          Finset.sum_le_sum fun r hr => hcard_le_of_sub S₁ hS₁sub r
            (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
        have haj : 1 ≤ D.a j := D.ha_pos (Finset.mem_erase.mp hjN').2
        omega
      · have hne_a1_0 : ({D.a D.r₁} : Finset ℕ) ≠ ∅ := by simp
        have hne_a1_1 : ({D.a D.r₁} : Finset ℕ) ≠ {1} := by
          intro h
          have : D.a D.r₁ ∈ ({1} : Finset ℕ) := h ▸ by simp
          simp only [Finset.mem_singleton] at this; have := D.ha₁_ge2; omega
        obtain ⟨S, hSinj, hSsub, hSr₁, hSpres⟩ :=
          force_val_on_equal_len N' D.a S₁ hS₁inj hS₁sub D.r₁ D.hr₁N' {D.a D.r₁}
            (by intro z hz; simp only [Finset.mem_singleton] at hz; rw [hz]
                exact Finset.mem_Icc.mpr ⟨by have := D.ha₁_ge2; omega, le_rfl⟩)
            (fun y hy hyT => by
              have h1 : D.a D.r₁ ≤ D.a y := (Finset.mem_Icc.mp (hS₁sub y hy (hyT.symm ▸ by simp))).2
              have h2 : D.a y ≤ D.a D.r₁ := D.hr₁_max y hy
              omega)
        have hSj : S j = ∅ := by
          rw [hSpres j hjN' (by rw [hS₁j]; exact hne_a1_0.symm) hj1, hS₁j]
        have hSm : S m = {1} := by
          rw [hSpres m hmN' (by rw [hS₁m]; exact hne_a1_1.symm) hm1, hS₁m]
        refine ⟨S, hSinj, hSsub, ⟨m, hmN', hSm⟩, ?_⟩
        rw [← Finset.add_sum_erase N' (fun r => (S r).card) D.hr₁N',
            ← Finset.add_sum_erase (N'.erase D.r₁) (fun r => (S r).card) (Finset.mem_erase.mpr ⟨hj1, hjN'⟩),
            ← Finset.add_sum_erase (N'.erase D.r₁) D.a (Finset.mem_erase.mpr ⟨hj1, hjN'⟩),
            hSr₁, hSj, Finset.card_singleton, Finset.card_empty]
        have hrest : ∑ r ∈ (N'.erase D.r₁).erase j, (S r).card ≤ ∑ r ∈ (N'.erase D.r₁).erase j, D.a r :=
          Finset.sum_le_sum fun r hr => hcard_le_of_sub S hSsub r
            (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
        have haj : 1 ≤ D.a j := D.ha_pos (Finset.mem_erase.mp hjN').2
        omega
  · push Not at h0
    let S₁ := Function.update D.S₀ D.r₁ ∅
    have hS₁inj : Set.InjOn S₁ ↑N' := by
      intro u hu v hv heq
      by_cases hu1 : u = D.r₁ <;> by_cases hv1 : v = D.r₁
      · exact hu1.trans hv1.symm
      · rw [hu1] at heq; simp only [S₁, Function.update_self, Function.update_of_ne hv1] at heq
        exact False.elim ((Finset.nonempty_iff_ne_empty.mp (h0 v hv)) heq.symm)
      · rw [hv1] at heq; simp only [S₁, Function.update_self, Function.update_of_ne hu1] at heq
        exact False.elim ((Finset.nonempty_iff_ne_empty.mp (h0 u hu)) heq)
      · simp only [S₁, Function.update_of_ne hu1, Function.update_of_ne hv1] at heq
        exact hS₀_inj' hu hv heq
    have hS₁sub : ∀ r ∈ N', S₁ r ⊆ Finset.Icc 1 (D.a r) := by
      intro r hr
      by_cases hr1 : r = D.r₁
      · rw [hr1]; simp [S₁]
      · simp [S₁, Function.update_of_ne hr1, hS₀_sub' r hr]
    obtain ⟨S, hSinj, hSsub, hSr₁, hm⟩ :=
      hensure_one S₁ hS₁inj hS₁sub D.r₁ D.hr₁N' (by simp [S₁]) r₂ hr₂N' hr₂_ne1
    refine ⟨S, hSinj, hSsub, hm, ?_⟩
    rw [← Finset.add_sum_erase N' (fun r => (S r).card) D.hr₁N', hSr₁]
    simp only [S₁, Function.update_self, Finset.card_empty, zero_add]
    exact Finset.sum_le_sum fun r hr => hcard_le_of_sub S hSsub r (Finset.mem_erase.mp hr).2

private lemma spider_case2_W2_forces {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : SpiderData V G) (ha₁_lt_a₀ : D.a D.r₁ < D.a D.r₀)
    (S_base : V → Finset ℕ) (hSb_inj : Set.InjOn S_base ↑(D.N.erase D.r₀))
    (S₂ : V → Finset ℕ) (hS₂_def : S₂ = Function.update S_base D.r₀ {D.a D.r₀})
    (hS₂_sub : ∀ r ∈ D.N, S₂ r ⊆ Finset.Icc 1 (D.a r))
    (W_rest : Finset V) (hW_rest_def : W_rest = Finset.univ.filter (fun v => v ≠ D.c ∧ D.leg v ≠ D.r₀ ∧ D.depth v ∈ S_base (D.leg v)))
    (v_top : V) (hv_topL : v_top ∈ D.legSet D.r₀) (hdv_top : D.depth v_top = D.a D.r₀)
    (w_one : V) (hw_one_rest : w_one ∈ W_rest) (hdw_one : D.depth w_one = 1)
    (hW_rest_card_ge2 : 2 ≤ W_rest.card)
    (hW₂_eq : W_of D S₂ true = insert D.c (insert v_top W_rest))
    (hW₂_val : (W_of D S₂ true).val = D.c ::ₘ v_top ::ₘ W_rest.val)
    (hres2 : ¬ IsMResolving G (W_of D S₂ true)) :
    D.a D.r₀ = W_rest.sup D.depth + 1 ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ W_rest.sup D.depth → (W_rest.filter (fun w => D.depth w = t)).card = 1 := by
  let W₂ := W_of D S₂ true
  let M := W_rest.sup D.depth
  have hW_rest_ne : W_rest.Nonempty := ⟨w_one, hw_one_rest⟩
  have hM_ge1 : 1 ≤ M := by have := Finset.le_sup (f := D.depth) hw_one_rest; rw [hdw_one] at this; exact this
  have hM_le_a₁ : M ≤ D.a D.r₁ := by
    refine Finset.sup_le fun w hw => ?_
    rw [hW_rest_def] at hw
    have hw' := (Finset.mem_filter.mp hw).2
    have hlr : D.leg w ∈ D.N.erase D.r₀ := Finset.mem_erase.mpr ⟨hw'.2.1, D.hleg_mem hw'.1⟩
    exact (D.hdepth_le_a (D.hmem_legSet.mpr ⟨hw'.1, rfl⟩)).trans (D.hr₁_max (D.leg w) hlr)
  have hM_lt_a₀ : M < D.a D.r₀ := lt_of_le_of_lt hM_le_a₁ ha₁_lt_a₀
  obtain ⟨w_max, hw_max_rest, hdw_max⟩ := Finset.exists_mem_eq_sup W_rest hW_rest_ne D.depth
  have hM_eq : D.depth w_max = M := hdw_max.symm
  let δ := D.a D.r₀ - M
  have hδ_pos : 1 ≤ δ := by omega
  have ha₀_eq : D.a D.r₀ = M + δ := by omega
  have hrest_prop : ∀ {w : V}, w ∈ W_rest → w ≠ D.c ∧ D.leg w ≠ D.r₀ ∧ D.depth w ∈ S_base (D.leg w) := by
    intro w hw; rw [hW_rest_def] at hw; exact (Finset.mem_filter.mp hw).2
  have hdist_r0_rest : ∀ {u w : V}, u ≠ D.c → D.leg u = D.r₀ → w ∈ W_rest → G.dist u w = D.depth u + D.depth w :=
    fun huc hlu hw => D.hdist_diff_leg huc (hrest_prop hw).1 (by rw [hlu]; exact (hrest_prop hw).2.1.symm)
  have hdist_v_top : ∀ {v : V}, v ≠ D.c → D.leg v ≠ D.r₀ → G.dist v v_top = D.depth v + D.a D.r₀ := fun hvc hlv => by
    rw [D.hdist_diff_leg hvc (D.hmem_legSet.mp hv_topL).1 (by rw [(D.hmem_legSet.mp hv_topL).2]; exact hlv), hdv_top]
  have hdist_u_top : ∀ {u : V}, u ≠ D.c → D.leg u = D.r₀ → G.dist u v_top = D.a D.r₀ - D.depth u := fun huc hlu => by
    rw [D.hdist_same_leg huc (D.hmem_legSet.mp hv_topL).1 (hlu.trans (D.hmem_legSet.mp hv_topL).2.symm), hdv_top]
    have := D.hdepth_le_a (D.hmem_legSet.mpr ⟨huc, hlu⟩); omega
  have hmax_N' : ∀ {v : V}, v ≠ D.c → D.leg v ≠ D.r₀ →
      (∀ x ∈ W₂.val.map (G.dist v), x ≤ D.a D.r₀ + D.depth v) ∧
      D.a D.r₀ + D.depth v ∈ W₂.val.map (G.dist v) := by
    intro v hvc hlv
    constructor
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := (mem_map_iff_exists W₂ (G.dist v) x).mp hx
      change w ∈ W_of D S₂ true at hw; rw [hW₂_eq] at hw; simp only [Finset.mem_insert] at hw
      rcases hw with hwc | hwt | hw
      · rw [hwc, SimpleGraph.dist_comm (u := v) (v := D.c), ← D.hdepth_def]; omega
      · rw [hwt, hdist_v_top hvc hlv]; omega
      · have htri : G.dist v w ≤ G.dist v D.c + G.dist D.c w := D.hT.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := v) (v := D.c), ← D.hdepth_def, ← D.hdepth_def] at htri
        have hdw : D.depth w ≤ M := Finset.le_sup (f := D.depth) hw
        omega
    · rw [mem_map_iff_exists]
      exact ⟨v_top, by change v_top ∈ W_of D S₂ true; rw [hW₂_eq]; simp, by rw [hdist_v_top hvc hlv]; omega⟩
  have hmax_c : (∀ x ∈ W₂.val.map (G.dist D.c), x ≤ D.a D.r₀) ∧ D.a D.r₀ ∈ W₂.val.map (G.dist D.c) := by
    constructor
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := (mem_map_iff_exists W₂ (G.dist D.c) x).mp hx
      change w ∈ W_of D S₂ true at hw; rw [hW₂_eq] at hw; simp only [Finset.mem_insert] at hw
      rcases hw with hwc | hwt | hw
      · rw [hwc, SimpleGraph.dist_self]; omega
      · rw [hwt, ← D.hdepth_def, hdv_top]
      · rw [← D.hdepth_def]; have := Finset.le_sup (f := D.depth) hw; omega
    · rw [mem_map_iff_exists]
      exact ⟨v_top, by change v_top ∈ W_of D S₂ true; rw [hW₂_eq]; simp, by rw [← D.hdepth_def, hdv_top]⟩
  have hsum_leg0 : ∀ {u : V}, u ≠ D.c → D.leg u = D.r₀ →
      (W₂.val.map (G.dist u)).sum = D.a D.r₀ + W_rest.card * D.depth u + ∑ w ∈ W_rest, D.depth w := by
    intro u huc hlu
    change ((W_of D S₂ true).val.map (G.dist u)).sum = _
    rw [hW₂_val, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        SimpleGraph.dist_comm (u := u) (v := D.c), ← D.hdepth_def, hdist_u_top huc hlu, sum_map_eq_sum]
    have hsum_r : ∑ w ∈ W_rest, G.dist u w = W_rest.card * D.depth u + ∑ w ∈ W_rest, D.depth w := by
      rw [Finset.sum_congr rfl fun w hw => hdist_r0_rest huc hlu hw, Finset.sum_add_distrib,
          Finset.sum_const, smul_eq_mul]
    have hle := D.hdepth_le_a (D.hmem_legSet.mpr ⟨huc, hlu⟩)
    rw [hsum_r]; omega
  have hsum_c : (W₂.val.map (G.dist D.c)).sum = D.a D.r₀ + ∑ w ∈ W_rest, D.depth w := by
    change ((W_of D S₂ true).val.map (G.dist D.c)).sum = _
    rw [hW₂_val, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        SimpleGraph.dist_self, ← D.hdepth_def, hdv_top, sum_map_eq_sum]
    have hsr : ∑ w ∈ W_rest, G.dist D.c w = ∑ w ∈ W_rest, D.depth w :=
      Finset.sum_congr rfl fun w _ => (D.hdepth_def w).symm
    rw [hsr]; omega
  unfold IsMResolving at hres2; push Not at hres2
  obtain ⟨u₂, v₂, huv₂, heq₂⟩ := hres2
  have hpair₂ : ∃ u v : V, u ≠ D.c ∧ D.leg u = D.r₀ ∧ v ≠ D.c ∧ D.leg v ≠ D.r₀ ∧
      W₂.val.map (G.dist u) = W₂.val.map (G.dist v) := by
    by_cases hu : u₂ = D.c
    · rw [hu] at heq₂
      have hv_ne : v₂ ≠ D.c := fun h => huv₂ (hu.trans h.symm)
      by_cases hlv : D.leg v₂ = D.r₀
      · have hs := congrArg Multiset.sum heq₂
        rw [hsum_c, hsum_leg0 hv_ne hlv] at hs
        have hpos := D.hdepth_pos hv_ne; nlinarith
      · have hm := multiset_max_eq_of_eq heq₂ hmax_c.1 hmax_c.2 (hmax_N' hv_ne hlv).1 (hmax_N' hv_ne hlv).2
        have := D.hdepth_pos hv_ne; omega
    · by_cases hv : v₂ = D.c
      · rw [hv] at heq₂
        by_cases hlu : D.leg u₂ = D.r₀
        · have hs := congrArg Multiset.sum heq₂
          rw [hsum_c, hsum_leg0 hu hlu] at hs
          have hpos := D.hdepth_pos hu; nlinarith
        · have hm := multiset_max_eq_of_eq heq₂ (hmax_N' hu hlu).1 (hmax_N' hu hlu).2 hmax_c.1 hmax_c.2
          have := D.hdepth_pos hu; omega
      · by_cases hlu : D.leg u₂ = D.r₀ <;> by_cases hlv : D.leg v₂ = D.r₀
        · have hs := congrArg Multiset.sum heq₂
          rw [hsum_leg0 hu hlu, hsum_leg0 hv hlv] at hs
          have hd : D.depth u₂ = D.depth v₂ := by nlinarith
          exact False.elim (huv₂ (D.huniq_same_leg (D.depth u₂) u₂ v₂ hu hv (hlu.trans hlv.symm) rfl hd.symm))
        · exact ⟨u₂, v₂, hu, hlu, hv, hlv, heq₂⟩
        · exact ⟨v₂, u₂, hv, hlv, hu, hlu, heq₂.symm⟩
        · have hm := multiset_max_eq_of_eq heq₂ (hmax_N' hu hlu).1 (hmax_N' hu hlu).2
            (hmax_N' hv hlv).1 (hmax_N' hv hlv).2
          have hd : D.depth u₂ = D.depth v₂ := by omega
          by_cases hll : D.leg u₂ = D.leg v₂
          · exact False.elim (huv₂ (D.huniq_same_leg (D.depth u₂) u₂ v₂ hu hv hll rfl hd.symm))
          · exfalso
            apply same_depth_sep D S₂ true hS₂_sub hu hv hd hll _ heq₂
            intro hSeq
            rw [hS₂_def, Function.update_of_ne hlu, Function.update_of_ne hlv] at hSeq
            exact hll (hSb_inj (Finset.mem_erase.mpr ⟨hlu, D.hleg_mem hu⟩)
              (Finset.mem_erase.mpr ⟨hlv, D.hleg_mem hv⟩) hSeq)
  obtain ⟨u, v, huc, hlu, hvc, hlv, heq_uv₂⟩ := hpair₂
  let d' := D.depth v
  have hd'_pos : 1 ≤ d' := D.hdepth_pos hvc
  have hmax_u₂ : (∀ x ∈ W₂.val.map (G.dist u), x ≤ max (D.a D.r₀ - D.depth u) (D.depth u + M)) ∧
      D.depth u + M ∈ W₂.val.map (G.dist u) := by
    constructor
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := (mem_map_iff_exists W₂ (G.dist u) x).mp hx
      change w ∈ W_of D S₂ true at hw; rw [hW₂_eq] at hw; simp only [Finset.mem_insert] at hw
      rcases hw with hwc | hwt | hw
      · rw [hwc, SimpleGraph.dist_comm (u := u) (v := D.c), ← D.hdepth_def]; omega
      · rw [hwt, hdist_u_top huc hlu]; omega
      · rw [hdist_r0_rest huc hlu hw]; have := Finset.le_sup (f := D.depth) hw; omega
    · rw [mem_map_iff_exists]
      exact ⟨w_max, by change w_max ∈ W_of D S₂ true; rw [hW₂_eq]; simp [hw_max_rest],
             by rw [hdist_r0_rest huc hlu hw_max_rest, hM_eq]⟩
  have hdu_eq : D.depth u = d' + δ := by
    have h1 : D.a D.r₀ + d' ≤ max (D.a D.r₀ - D.depth u) (D.depth u + M) :=
      hmax_u₂.1 (D.a D.r₀ + d') (heq_uv₂ ▸ (hmax_N' hvc hlv).2)
    have h2 : D.depth u + M ≤ D.a D.r₀ + d' :=
      (hmax_N' hvc hlv).1 (D.depth u + M) (heq_uv₂.symm ▸ hmax_u₂.2)
    have := D.hdepth_pos huc; omega
  have hd'_mem_u : d' ∈ W₂.val.map (G.dist u) := by
    rw [heq_uv₂, mem_map_iff_exists]
    exact ⟨D.c, by change D.c ∈ W_of D S₂ true; rw [hW₂_eq]; simp,
           by rw [SimpleGraph.dist_comm (u := v) (v := D.c), ← D.hdepth_def]⟩
  have hM_2d' : M = 2 * d' := by
    obtain ⟨w, hw, hdw⟩ := (mem_map_iff_exists W₂ (G.dist u) d').mp hd'_mem_u
    change w ∈ W_of D S₂ true at hw; rw [hW₂_eq] at hw; simp only [Finset.mem_insert] at hw
    rcases hw with hwc | hwt | hw
    · rw [hwc, SimpleGraph.dist_comm (u := u) (v := D.c), ← D.hdepth_def] at hdw; omega
    · rw [hwt, hdist_u_top huc hlu] at hdw; omega
    · rw [hdist_r0_rest huc hlu hw] at hdw; have := D.hdepth_pos (hrest_prop hw).1; omega
  have hW_rest_disj_v : ∀ w ∈ W_rest, D.leg w ≠ D.leg v := by
    intro w₀ hw₀ hlw₀
    have hlt_cnt : (W₂.filter (fun w => G.dist u w < d' + δ)).card =
                   (W₂.filter (fun w => G.dist v w < d' + δ)).card := by
      have h := congrArg (Multiset.filter (fun x => x < d' + δ)) heq_uv₂
      have hlen := congrArg Multiset.card h
      have hconv : ∀ (z : V), (Multiset.filter (fun x => x < d' + δ) (W₂.val.map (G.dist z))).card =
          (W₂.filter (fun w => G.dist z w < d' + δ)).card := fun z => by
        rw [Multiset.filter_map, Multiset.card_map]; rfl
      rw [hconv u, hconv v] at hlen; exact hlen
    have hu_sub : W₂.filter (fun w => G.dist u w < d' + δ) ⊆ {v_top} := by
      intro w hw
      obtain ⟨hwW, hlt⟩ := Finset.mem_filter.mp hw
      change w ∈ W_of D S₂ true at hwW; rw [hW₂_eq] at hwW; simp only [Finset.mem_insert] at hwW
      rcases hwW with hwc | hwt | hwR
      · rw [hwc, SimpleGraph.dist_comm (u := u) (v := D.c), ← D.hdepth_def] at hlt; omega
      · simp [hwt]
      · rw [hdist_r0_rest huc hlu hwR] at hlt; have := D.hdepth_pos (hrest_prop hwR).1; omega
    have hu_le1 : (W₂.filter (fun w => G.dist u w < d' + δ)).card ≤ 1 :=
      (Finset.card_le_card hu_sub).trans (by simp)
    have hv_sub2 : ({D.c, w₀} : Finset V) ⊆ W₂.filter (fun w => G.dist v w < d' + δ) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw1 | hw2
      · rw [hw1]; refine Finset.mem_filter.mpr ⟨by change D.c ∈ W_of D S₂ true; rw [hW₂_eq]; simp, ?_⟩
        rw [SimpleGraph.dist_comm (u := v) (v := D.c), ← D.hdepth_def]; omega
      · rw [hw2]; refine Finset.mem_filter.mpr ⟨by change w₀ ∈ W_of D S₂ true; rw [hW₂_eq]; simp [hw₀], ?_⟩
        rw [D.hdist_same_leg hvc (hrest_prop hw₀).1 hlw₀.symm]
        have h1 := D.hdepth_pos (hrest_prop hw₀).1
        have h2 : D.depth w₀ ≤ M := Finset.le_sup (f := D.depth) hw₀
        omega
    have hc_ne_w0 : D.c ≠ w₀ := (hrest_prop hw₀).1.symm
    have hv_ge2 : 2 ≤ (W₂.filter (fun w => G.dist v w < d' + δ)).card := by
      have := Finset.card_le_card hv_sub2
      rw [Finset.card_insert_of_notMem (by simp [hc_ne_w0]), Finset.card_singleton] at this; exact this
    omega
  have hd'1_mem_u : d' + 1 ∈ W₂.val.map (G.dist u) := by
    rw [heq_uv₂, mem_map_iff_exists]
    refine ⟨w_one, by change w_one ∈ W_of D S₂ true; rw [hW₂_eq]; simp [hw_one_rest], ?_⟩
    rw [D.hdist_diff_leg hvc (hrest_prop hw_one_rest).1 (hW_rest_disj_v w_one hw_one_rest).symm, hdw_one]
  have hδ_eq1 : δ = 1 := by
    obtain ⟨w, hw, hdw⟩ := (mem_map_iff_exists W₂ (G.dist u) (d' + 1)).mp hd'1_mem_u
    change w ∈ W_of D S₂ true at hw; rw [hW₂_eq] at hw; simp only [Finset.mem_insert] at hw
    rcases hw with hwc | hwt | hw
    · rw [hwc, SimpleGraph.dist_comm (u := u) (v := D.c), ← D.hdepth_def] at hdw; omega
    · rw [hwt, hdist_u_top huc hlu] at hdw; omega
    · rw [hdist_r0_rest huc hlu hw] at hdw; have := D.hdepth_pos (hrest_prop hw).1; omega
  refine ⟨by omega, ?_⟩
  intro t ht1 htM
  induction t with
  | zero => omega
  | succ s ih =>
    have hcnt := congrArg (Multiset.count (d' + (s + 1))) heq_uv₂
    rw [count_map_eq_card_filter, count_map_eq_card_filter] at hcnt
    have hRHS : W₂.filter (fun w => G.dist v w = d' + (s + 1)) =
        W_rest.filter (fun w => D.depth w = s + 1) := by
      ext w; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hwW, hd⟩
        change w ∈ W_of D S₂ true at hwW; rw [hW₂_eq] at hwW; simp only [Finset.mem_insert] at hwW
        rcases hwW with hwc | hwt | hwR
        · rw [hwc, SimpleGraph.dist_comm (u := v) (v := D.c), ← D.hdepth_def] at hd; omega
        · rw [hwt, hdist_v_top hvc hlv] at hd; omega
        · rw [D.hdist_diff_leg hvc (hrest_prop hwR).1 (hW_rest_disj_v w hwR).symm] at hd
          exact ⟨hwR, by omega⟩
      · rintro ⟨hwR, hd⟩
        refine ⟨by change w ∈ W_of D S₂ true; rw [hW₂_eq]; simp [hwR], ?_⟩
        rw [D.hdist_diff_leg hvc (hrest_prop hwR).1 (hW_rest_disj_v w hwR).symm, hd]
    rw [hRHS] at hcnt
    cases s with
    | zero =>
      have hLHS : W₂.filter (fun w => G.dist u w = d' + 1) = {D.c} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwW, hd⟩
          change w ∈ W_of D S₂ true at hwW; rw [hW₂_eq] at hwW; simp only [Finset.mem_insert] at hwW
          rcases hwW with hwc | hwt | hwR
          · exact hwc
          · rw [hwt, hdist_u_top huc hlu] at hd; omega
          · rw [hdist_r0_rest huc hlu hwR] at hd; have := D.hdepth_pos (hrest_prop hwR).1; omega
        · rintro rfl
          refine ⟨by change D.c ∈ W_of D S₂ true; rw [hW₂_eq]; simp, ?_⟩
          rw [SimpleGraph.dist_comm (u := u) (v := D.c), ← D.hdepth_def]; omega
      rw [hLHS, Finset.card_singleton] at hcnt; exact hcnt.symm
    | succ k =>
      have hLHS : W₂.filter (fun w => G.dist u w = d' + (k + 1 + 1)) =
          W_rest.filter (fun w => D.depth w = k + 1) := by
        ext w; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hwW, hd⟩
          change w ∈ W_of D S₂ true at hwW; rw [hW₂_eq] at hwW; simp only [Finset.mem_insert] at hwW
          rcases hwW with hwc | hwt | hwR
          · rw [hwc, SimpleGraph.dist_comm (u := u) (v := D.c), ← D.hdepth_def] at hd; omega
          · rw [hwt, hdist_u_top huc hlu] at hd; omega
          · rw [hdist_r0_rest huc hlu hwR] at hd; exact ⟨hwR, by omega⟩
        · rintro ⟨hwR, hd⟩
          refine ⟨by change w ∈ W_of D S₂ true; rw [hW₂_eq]; simp [hwR], ?_⟩
          rw [hdist_r0_rest huc hlu hwR]; omega
      rw [hLHS] at hcnt; rw [← hcnt]; exact ih (by omega) (by omega)

private lemma spider_case2_W1_contra {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : SpiderData V G)
    (S_base : V → Finset ℕ) (hSb_inj : Set.InjOn S_base ↑(D.N.erase D.r₀))
    (hSb_sub : ∀ r ∈ D.N.erase D.r₀, S_base r ⊆ Finset.Icc 1 (D.a r))
    (S₁ : V → Finset ℕ) (hS₁_def : S₁ = Function.update S_base D.r₀ {1, D.a D.r₀})
    (hS₁_sub : ∀ r ∈ D.N, S₁ r ⊆ Finset.Icc 1 (D.a r))
    (W_rest : Finset V) (hW_rest_def : W_rest = Finset.univ.filter (fun v => v ≠ D.c ∧ D.leg v ≠ D.r₀ ∧ D.depth v ∈ S_base (D.leg v)))
    (v_top : V) (hv_topL : v_top ∈ D.legSet D.r₀) (hdv_top : D.depth v_top = D.a D.r₀)
    (v_one0 : V) (hv_one0L : v_one0 ∈ D.legSet D.r₀) (hdv_one0 : D.depth v_one0 = 1)
    (w_one : V) (hw_one_rest : w_one ∈ W_rest) (hdw_one : D.depth w_one = 1)
    (hW_rest_card_ge2 : 2 ≤ W_rest.card)
    (hW₁_eq : W_of D S₁ false = insert v_one0 (insert v_top W_rest))
    (hW₁_val : (W_of D S₁ false).val = v_one0 ::ₘ v_top ::ₘ W_rest.val)
    (ha₀_eq : D.a D.r₀ = W_rest.sup D.depth + 1)
    (hcount_depth : ∀ t : ℕ, 1 ≤ t → t ≤ W_rest.sup D.depth → (W_rest.filter (fun w => D.depth w = t)).card = 1)
    (hres1 : ¬ IsMResolving G (W_of D S₁ false)) : False := by
  let W₁ := W_of D S₁ false
  let M := W_rest.sup D.depth
  have hW_rest_ne : W_rest.Nonempty := ⟨w_one, hw_one_rest⟩
  have hM_ge1 : 1 ≤ M := by have := Finset.le_sup (f := D.depth) hw_one_rest; rw [hdw_one] at this; exact this
  obtain ⟨w_max, hw_max_rest, hdw_max⟩ := Finset.exists_mem_eq_sup W_rest hW_rest_ne D.depth
  have hM_eq : D.depth w_max = M := hdw_max.symm
  have hrest_prop : ∀ {w : V}, w ∈ W_rest → w ≠ D.c ∧ D.leg w ≠ D.r₀ ∧ D.depth w ∈ S_base (D.leg w) := by
    intro w hw; rw [hW_rest_def] at hw; exact (Finset.mem_filter.mp hw).2
  have hdist_r0_rest : ∀ {u w : V}, u ≠ D.c → D.leg u = D.r₀ → w ∈ W_rest → G.dist u w = D.depth u + D.depth w :=
    fun huc hlu hw => D.hdist_diff_leg huc (hrest_prop hw).1 (by rw [hlu]; exact (hrest_prop hw).2.1.symm)
  have hdist_v_top : ∀ {v : V}, v ≠ D.c → D.leg v ≠ D.r₀ → G.dist v v_top = D.depth v + D.a D.r₀ := fun hvc hlv => by
    rw [D.hdist_diff_leg hvc (D.hmem_legSet.mp hv_topL).1 (by rw [(D.hmem_legSet.mp hv_topL).2]; exact hlv), hdv_top]
  have hdist_v_one0 : ∀ {v : V}, v ≠ D.c → D.leg v ≠ D.r₀ → G.dist v v_one0 = D.depth v + 1 := fun hvc hlv => by
    rw [D.hdist_diff_leg hvc (D.hmem_legSet.mp hv_one0L).1 (by rw [(D.hmem_legSet.mp hv_one0L).2]; exact hlv), hdv_one0]
  have hdist_u_top : ∀ {u : V}, u ≠ D.c → D.leg u = D.r₀ → G.dist u v_top = D.a D.r₀ - D.depth u := fun huc hlu => by
    rw [D.hdist_same_leg huc (D.hmem_legSet.mp hv_topL).1 (hlu.trans (D.hmem_legSet.mp hv_topL).2.symm), hdv_top]
    have := D.hdepth_le_a (D.hmem_legSet.mpr ⟨huc, hlu⟩); omega
  have hdist_u_one0 : ∀ {u : V}, u ≠ D.c → D.leg u = D.r₀ → G.dist u v_one0 = D.depth u - 1 := fun huc hlu => by
    rw [D.hdist_same_leg huc (D.hmem_legSet.mp hv_one0L).1 (hlu.trans (D.hmem_legSet.mp hv_one0L).2.symm), hdv_one0]
    have := D.hdepth_pos huc; omega
  have hmax_N' : ∀ {v : V}, v ≠ D.c → D.leg v ≠ D.r₀ →
      (∀ x ∈ W₁.val.map (G.dist v), x ≤ D.a D.r₀ + D.depth v) ∧
      D.a D.r₀ + D.depth v ∈ W₁.val.map (G.dist v) := by
    intro v hvc hlv
    constructor
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := (mem_map_iff_exists W₁ (G.dist v) x).mp hx
      change w ∈ W_of D S₁ false at hw; rw [hW₁_eq] at hw; simp only [Finset.mem_insert] at hw
      rcases hw with hw1 | hwt | hw
      · rw [hw1, hdist_v_one0 hvc hlv]; omega
      · rw [hwt, hdist_v_top hvc hlv]; omega
      · have htri : G.dist v w ≤ G.dist v D.c + G.dist D.c w := D.hT.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := v) (v := D.c), ← D.hdepth_def, ← D.hdepth_def] at htri
        have hdw : D.depth w ≤ M := Finset.le_sup (f := D.depth) hw
        omega
    · rw [mem_map_iff_exists]
      exact ⟨v_top, by change v_top ∈ W_of D S₁ false; rw [hW₁_eq]; simp, by rw [hdist_v_top hvc hlv]; omega⟩
  have hmax_c : (∀ x ∈ W₁.val.map (G.dist D.c), x ≤ D.a D.r₀) ∧ D.a D.r₀ ∈ W₁.val.map (G.dist D.c) := by
    constructor
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := (mem_map_iff_exists W₁ (G.dist D.c) x).mp hx
      change w ∈ W_of D S₁ false at hw; rw [hW₁_eq] at hw; simp only [Finset.mem_insert] at hw
      rcases hw with hw1 | hwt | hw
      · rw [hw1, ← D.hdepth_def, hdv_one0]; omega
      · rw [hwt, ← D.hdepth_def, hdv_top]
      · rw [← D.hdepth_def]; have := Finset.le_sup (f := D.depth) hw; omega
    · rw [mem_map_iff_exists]
      exact ⟨v_top, by change v_top ∈ W_of D S₁ false; rw [hW₁_eq]; simp, by rw [← D.hdepth_def, hdv_top]⟩
  have hsum_leg0 : ∀ {x : V}, x ≠ D.c → D.leg x = D.r₀ →
      (W₁.val.map (G.dist x)).sum = (D.a D.r₀ - 1) + W_rest.card * D.depth x + ∑ w ∈ W_rest, D.depth w := by
    intro x hxc hlx
    change ((W_of D S₁ false).val.map (G.dist x)).sum = _
    rw [hW₁_val, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        hdist_u_one0 hxc hlx, hdist_u_top hxc hlx, sum_map_eq_sum]
    have hsum_r : ∑ w ∈ W_rest, G.dist x w = W_rest.card * D.depth x + ∑ w ∈ W_rest, D.depth w := by
      rw [Finset.sum_congr rfl fun w hw => hdist_r0_rest hxc hlx hw, Finset.sum_add_distrib,
          Finset.sum_const, smul_eq_mul]
    have hpos := D.hdepth_pos hxc
    have hle := D.hdepth_le_a (D.hmem_legSet.mpr ⟨hxc, hlx⟩)
    rw [hsum_r]; omega
  have hsum_c : (W₁.val.map (G.dist D.c)).sum = 1 + D.a D.r₀ + ∑ w ∈ W_rest, D.depth w := by
    change ((W_of D S₁ false).val.map (G.dist D.c)).sum = _
    rw [hW₁_val, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ← D.hdepth_def, hdv_one0, ← D.hdepth_def, hdv_top, sum_map_eq_sum]
    have hsr : ∑ w ∈ W_rest, G.dist D.c w = ∑ w ∈ W_rest, D.depth w :=
      Finset.sum_congr rfl fun w _ => (D.hdepth_def w).symm
    rw [hsr]; omega
  have hzero_c : 0 ∉ W₁.val.map (G.dist D.c) := by
    rw [mem_map_iff_exists]
    rintro ⟨w, hwW, hdw⟩
    have hwc : w = D.c := (D.hdepth_zero_iff w).mp (by rw [D.hdepth_def]; exact hdw)
    rw [hwc] at hwW
    rcases (mem_W_of D S₁ false D.c).mp hwW with ⟨_, h⟩ | ⟨h, _⟩
    · simp at h
    · exact h rfl
  unfold IsMResolving at hres1; push Not at hres1
  obtain ⟨u₁, v₁, huv₁, heq₁⟩ := hres1
  have hpair₁ : ∃ x y : V, x ≠ D.c ∧ D.leg x = D.r₀ ∧ y ≠ D.c ∧ D.leg y ≠ D.r₀ ∧
      W₁.val.map (G.dist x) = W₁.val.map (G.dist y) := by
    by_cases hu : u₁ = D.c
    · rw [hu] at heq₁
      have hv_ne : v₁ ≠ D.c := fun h => huv₁ (hu.trans h.symm)
      by_cases hlv : D.leg v₁ = D.r₀
      · by_cases hd1 : D.depth v₁ = 1
        · have hv1_eq : v₁ = v_one0 :=
            D.huniq_same_leg 1 v₁ v_one0 hv_ne (D.hmem_legSet.mp hv_one0L).1
              (hlv.trans (D.hmem_legSet.mp hv_one0L).2.symm) hd1 hdv_one0
          have h0mem : 0 ∈ W₁.val.map (G.dist v₁) :=
            (mem_map_iff_exists W₁ (G.dist v₁) 0).mpr
              ⟨v₁, by change v₁ ∈ W_of D S₁ false; rw [hv1_eq, hW₁_eq]; simp, SimpleGraph.dist_self⟩
          exact False.elim (hzero_c (heq₁ ▸ h0mem))
        · have hs := congrArg Multiset.sum heq₁
          rw [hsum_c, hsum_leg0 hv_ne hlv] at hs
          have hpos := D.hdepth_pos hv_ne; have hge2 : 2 ≤ D.depth v₁ := by omega
          have hmul : 4 ≤ W_rest.card * D.depth v₁ := by nlinarith
          omega
      · have hm := multiset_max_eq_of_eq heq₁ hmax_c.1 hmax_c.2 (hmax_N' hv_ne hlv).1 (hmax_N' hv_ne hlv).2
        have := D.hdepth_pos hv_ne; omega
    · by_cases hv : v₁ = D.c
      · rw [hv] at heq₁
        by_cases hlu : D.leg u₁ = D.r₀
        · by_cases hd1 : D.depth u₁ = 1
          · have hu1_eq : u₁ = v_one0 :=
              D.huniq_same_leg 1 u₁ v_one0 hu (D.hmem_legSet.mp hv_one0L).1
                (hlu.trans (D.hmem_legSet.mp hv_one0L).2.symm) hd1 hdv_one0
            have h0mem : 0 ∈ W₁.val.map (G.dist u₁) :=
              (mem_map_iff_exists W₁ (G.dist u₁) 0).mpr
                ⟨u₁, by change u₁ ∈ W_of D S₁ false; rw [hu1_eq, hW₁_eq]; simp, SimpleGraph.dist_self⟩
            exact False.elim (hzero_c (heq₁.symm ▸ h0mem))
          · have hs := congrArg Multiset.sum heq₁
            rw [hsum_c, hsum_leg0 hu hlu] at hs
            have hpos := D.hdepth_pos hu; have hge2 : 2 ≤ D.depth u₁ := by omega
            have hmul : 4 ≤ W_rest.card * D.depth u₁ := by nlinarith
            omega
        · have hm := multiset_max_eq_of_eq heq₁ (hmax_N' hu hlu).1 (hmax_N' hu hlu).2 hmax_c.1 hmax_c.2
          have := D.hdepth_pos hu; omega
      · by_cases hlu : D.leg u₁ = D.r₀ <;> by_cases hlv : D.leg v₁ = D.r₀
        · have hs := congrArg Multiset.sum heq₁
          rw [hsum_leg0 hu hlu, hsum_leg0 hv hlv] at hs
          have hd : D.depth u₁ = D.depth v₁ := by nlinarith
          exact False.elim (huv₁ (D.huniq_same_leg (D.depth u₁) u₁ v₁ hu hv (hlu.trans hlv.symm) rfl hd.symm))
        · exact ⟨u₁, v₁, hu, hlu, hv, hlv, heq₁⟩
        · exact ⟨v₁, u₁, hv, hlv, hu, hlu, heq₁.symm⟩
        · have hm := multiset_max_eq_of_eq heq₁ (hmax_N' hu hlu).1 (hmax_N' hu hlu).2
            (hmax_N' hv hlv).1 (hmax_N' hv hlv).2
          have hd : D.depth u₁ = D.depth v₁ := by omega
          by_cases hll : D.leg u₁ = D.leg v₁
          · exact False.elim (huv₁ (D.huniq_same_leg (D.depth u₁) u₁ v₁ hu hv hll rfl hd.symm))
          · exfalso
            apply same_depth_sep D S₁ false hS₁_sub hu hv hd hll _ heq₁
            intro hSeq
            rw [hS₁_def, Function.update_of_ne hlu, Function.update_of_ne hlv] at hSeq
            exact hll (hSb_inj (Finset.mem_erase.mpr ⟨hlu, D.hleg_mem hu⟩)
              (Finset.mem_erase.mpr ⟨hlv, D.hleg_mem hv⟩) hSeq)
  obtain ⟨x, y, hxc, hlx, hyc, hly, heq_xy₁⟩ := hpair₁
  let d := D.depth y
  have hd_pos : 1 ≤ d := D.hdepth_pos hyc
  have hmax_x₁ : (∀ z ∈ W₁.val.map (G.dist x), z ≤ max (D.a D.r₀ - D.depth x) (D.depth x + M)) ∧
      D.depth x + M ∈ W₁.val.map (G.dist x) := by
    constructor
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := (mem_map_iff_exists W₁ (G.dist x) z).mp hz
      change w ∈ W_of D S₁ false at hw; rw [hW₁_eq] at hw; simp only [Finset.mem_insert] at hw
      rcases hw with hw1 | hwt | hw
      · rw [hw1, hdist_u_one0 hxc hlx]; omega
      · rw [hwt, hdist_u_top hxc hlx]; omega
      · rw [hdist_r0_rest hxc hlx hw]; have := Finset.le_sup (f := D.depth) hw; omega
    · rw [mem_map_iff_exists]
      exact ⟨w_max, by change w_max ∈ W_of D S₁ false; rw [hW₁_eq]; simp [hw_max_rest],
             by rw [hdist_r0_rest hxc hlx hw_max_rest, hM_eq]⟩
  have hdx_eq : D.depth x = d + 1 := by
    have h1 : D.a D.r₀ + d ≤ max (D.a D.r₀ - D.depth x) (D.depth x + M) :=
      hmax_x₁.1 (D.a D.r₀ + d) (heq_xy₁ ▸ (hmax_N' hyc hly).2)
    have h2 : D.depth x + M ≤ D.a D.r₀ + d :=
      (hmax_N' hyc hly).1 (D.depth x + M) (heq_xy₁.symm ▸ hmax_x₁.2)
    have := D.hdepth_pos hxc; omega
  by_cases h1in : 1 ∈ S_base (D.leg y)
  · by_cases hge2 : ∃ e ∈ S_base (D.leg y), 2 ≤ e
    · have hSy_ne : (S_base (D.leg y)).Nonempty := ⟨1, h1in⟩
      let e := (S_base (D.leg y)).max' hSy_ne
      have heS : e ∈ S_base (D.leg y) := Finset.max'_mem _ hSy_ne
      have he_max : ∀ z ∈ S_base (D.leg y), z ≤ e := fun z hz => Finset.le_max' _ z hz
      have he2 : 2 ≤ e := by obtain ⟨e₀, he₀S, he₀2⟩ := hge2; exact le_trans he₀2 (he_max e₀ he₀S)
      have heM : e ≤ M := by
        have hle_a := (Finset.mem_Icc.mp (hSb_sub (D.leg y) (Finset.mem_erase.mpr ⟨hly, D.hleg_mem hyc⟩) heS)).2
        obtain ⟨we, hweL, hdwe⟩ := D.hexists_at_depth (D.hleg_mem hyc) e (by omega) hle_a
        have hweR : we ∈ W_rest := by
          rw [hW_rest_def]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(D.hmem_legSet.mp hweL).1, by rw [(D.hmem_legSet.mp hweL).2]; exact hly,
                 by rw [hdwe, (D.hmem_legSet.mp hweL).2]; exact heS⟩
        have := Finset.le_sup (f := D.depth) hweR; omega
      have hprev_card := hcount_depth (e - 1) (by omega) (by omega)
      obtain ⟨w_prev, hw_prev⟩ := Finset.card_pos.mp (by omega : 0 < (W_rest.filter (fun w => D.depth w = e - 1)).card)
      obtain ⟨hw_prevR, hdw_prev⟩ := Finset.mem_filter.mp hw_prev
      have hde_mem_y : d + e ∈ W₁.val.map (G.dist y) := by
        rw [← heq_xy₁, mem_map_iff_exists]
        refine ⟨w_prev, by change w_prev ∈ W_of D S₁ false; rw [hW₁_eq]; simp [hw_prevR], ?_⟩
        rw [hdist_r0_rest hxc hlx hw_prevR, hdx_eq, hdw_prev]; omega
      obtain ⟨w, hwW, hdw⟩ := (mem_map_iff_exists W₁ (G.dist y) (d + e)).mp hde_mem_y
      change w ∈ W_of D S₁ false at hwW; rw [hW₁_eq] at hwW; simp only [Finset.mem_insert] at hwW
      rcases hwW with hw1 | hwt | hwR
      · rw [hw1, hdist_v_one0 hyc hly] at hdw; omega
      · rw [hwt, hdist_v_top hyc hly] at hdw; omega
      · by_cases hlw : D.leg w = D.leg y
        · rw [D.hdist_same_leg hyc (hrest_prop hwR).1 hlw.symm] at hdw
          have hdwS : D.depth w ∈ S_base (D.leg y) := by have h := (hrest_prop hwR).2.2; rw [hlw] at h; exact h
          have hdw_le_e : D.depth w ≤ e := he_max (D.depth w) hdwS
          have hdw1 : 1 ≤ D.depth w := D.hdepth_pos (hrest_prop hwR).1
          omega
        · rw [D.hdist_diff_leg hyc (hrest_prop hwR).1 (Ne.symm hlw)] at hdw
          have hdwe : D.depth w = e := by omega
          have hle_a := (Finset.mem_Icc.mp (hSb_sub (D.leg y) (Finset.mem_erase.mpr ⟨hly, D.hleg_mem hyc⟩) heS)).2
          obtain ⟨we, hweL, hdwe'⟩ := D.hexists_at_depth (D.hleg_mem hyc) e (by omega) hle_a
          have hweR : we ∈ W_rest := by
            rw [hW_rest_def]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(D.hmem_legSet.mp hweL).1, by rw [(D.hmem_legSet.mp hweL).2]; exact hly,
                   by rw [hdwe', (D.hmem_legSet.mp hweL).2]; exact heS⟩
          have hcard1 : (W_rest.filter (fun w => D.depth w = e)).card ≤ 1 := by
            have := hcount_depth e (by omega) heM; omega
          have hweq : w = we := Finset.card_le_one.mp hcard1
            w (Finset.mem_filter.mpr ⟨hwR, hdwe⟩) we (Finset.mem_filter.mpr ⟨hweR, hdwe'⟩)
          exact hlw (by rw [hweq, (D.hmem_legSet.mp hweL).2])
    · have hd1_mem_x : d + 1 ∈ W₁.val.map (G.dist x) := by
        rw [heq_xy₁, mem_map_iff_exists]
        exact ⟨v_one0, by change v_one0 ∈ W_of D S₁ false; rw [hW₁_eq]; simp, hdist_v_one0 hyc hly⟩
      have hMd : M - d = d + 1 := by
        obtain ⟨w, hwW, hdw⟩ := (mem_map_iff_exists W₁ (G.dist x) (d + 1)).mp hd1_mem_x
        change w ∈ W_of D S₁ false at hwW; rw [hW₁_eq] at hwW; simp only [Finset.mem_insert] at hwW
        rcases hwW with hw1 | hwt | hwR
        · rw [hw1, hdist_u_one0 hxc hlx] at hdw; omega
        · rw [hwt, hdist_u_top hxc hlx] at hdw; omega
        · rw [hdist_r0_rest hxc hlx hwR] at hdw; have := D.hdepth_pos (hrest_prop hwR).1; omega
      obtain ⟨wy1, hwy1L, hdwy1⟩ := D.hexists_at_depth (D.hleg_mem hyc) 1 le_rfl (D.ha_pos (D.hleg_mem hyc))
      have hwy1W : wy1 ∈ W₁ := by
        change wy1 ∈ W_of D S₁ false; rw [hW₁_eq]; simp only [Finset.mem_insert]; right; right
        rw [hW_rest_def]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(D.hmem_legSet.mp hwy1L).1, by rw [(D.hmem_legSet.mp hwy1L).2]; exact hly,
               by rw [hdwy1, (D.hmem_legSet.mp hwy1L).2]; exact h1in⟩
      have hdm1_mem_x : d - 1 ∈ W₁.val.map (G.dist x) := by
        rw [heq_xy₁, mem_map_iff_exists]
        refine ⟨wy1, hwy1W, ?_⟩
        rw [D.hdist_same_leg hyc (D.hmem_legSet.mp hwy1L).1 (D.hmem_legSet.mp hwy1L).2.symm, hdwy1]
        change (d - 1) + (1 - d) = d - 1; omega
      obtain ⟨w, hwW, hdw⟩ := (mem_map_iff_exists W₁ (G.dist x) (d - 1)).mp hdm1_mem_x
      change w ∈ W_of D S₁ false at hwW; rw [hW₁_eq] at hwW; simp only [Finset.mem_insert] at hwW
      rcases hwW with hw1 | hwt | hwR
      · rw [hw1, hdist_u_one0 hxc hlx] at hdw; omega
      · rw [hwt, hdist_u_top hxc hlx] at hdw; omega
      · rw [hdist_r0_rest hxc hlx hwR] at hdw; have := D.hdepth_pos (hrest_prop hwR).1; omega
  · have hcnt := congrArg (Multiset.count (d + 1)) heq_xy₁
    rw [count_map_eq_card_filter, count_map_eq_card_filter] at hcnt
    have hx_sub : W₁.filter (fun w => G.dist x w = d + 1) ⊆ {v_top} := by
      intro w hw
      obtain ⟨hwW, hdw⟩ := Finset.mem_filter.mp hw
      change w ∈ W_of D S₁ false at hwW; rw [hW₁_eq] at hwW; simp only [Finset.mem_insert] at hwW
      rcases hwW with hw1 | hwt | hwR
      · rw [hw1, hdist_u_one0 hxc hlx] at hdw; omega
      · simp [hwt]
      · rw [hdist_r0_rest hxc hlx hwR] at hdw; have := D.hdepth_pos (hrest_prop hwR).1; omega
    have hx_le1 : (W₁.filter (fun w => G.dist x w = d + 1)).card ≤ 1 :=
      (Finset.card_le_card hx_sub).trans (by simp)
    have hw_one_nely : D.leg w_one ≠ D.leg y := fun h => by
      have := (hrest_prop hw_one_rest).2.2; rw [hdw_one, h] at this; exact h1in this
    have hv_one0_ne_w_one : v_one0 ≠ w_one := fun h => by
      have := congrArg D.leg h; rw [(D.hmem_legSet.mp hv_one0L).2] at this
      exact (hrest_prop hw_one_rest).2.1 this.symm
    have hy_sub2 : ({v_one0, w_one} : Finset V) ⊆ W₁.filter (fun w => G.dist y w = d + 1) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw1 | hw2
      · rw [hw1]; exact Finset.mem_filter.mpr ⟨by change v_one0 ∈ W_of D S₁ false; rw [hW₁_eq]; simp, hdist_v_one0 hyc hly⟩
      · rw [hw2]; refine Finset.mem_filter.mpr ⟨by change w_one ∈ W_of D S₁ false; rw [hW₁_eq]; simp [hw_one_rest], ?_⟩
        rw [D.hdist_diff_leg hyc (hrest_prop hw_one_rest).1 hw_one_nely.symm, hdw_one]
    have hy_ge2 : 2 ≤ (W₁.filter (fun w => G.dist y w = d + 1)).card := by
      have := Finset.card_le_card hy_sub2
      rw [Finset.card_insert_of_notMem (by simp [hv_one0_ne_w_one]), Finset.card_singleton] at this; exact this
    omega

private lemma spider_case2 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : SpiderData V G) (ha₁_lt_a₀ : D.a D.r₁ < D.a D.r₀) :
    ∃ W : Finset V, IsMResolving G W ∧ W.card + G.diam ≤ Fintype.card V + 1 := by
  let N' := D.N.erase D.r₀
  have hN'_card : 3 ≤ N'.card := by
    rw [show N' = D.N.erase D.r₀ from rfl, Finset.card_erase_of_mem D.hr₀N]; have := D.hN_card; omega
  obtain ⟨S_base, hSb_inj, hSb_sub, ⟨m_one, hm_oneN', hSb_one⟩, hSb_sum⟩ := spider_case2_build_S D
  let S₁ := Function.update S_base D.r₀ {1, D.a D.r₀}
  let S₂ := Function.update S_base D.r₀ {D.a D.r₀}
  have ha₀_ge3 : 3 ≤ D.a D.r₀ := by have := D.ha₁_ge2; omega
  have hS₁_sub : ∀ r ∈ D.N, S₁ r ⊆ Finset.Icc 1 (D.a r) := by
    intro r hr
    by_cases hr0 : r = D.r₀
    · rw [hr0]; intro z hz
      simp only [S₁, Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · simp [S₁, Function.update_of_ne hr0, hSb_sub r (Finset.mem_erase.mpr ⟨hr0, hr⟩)]
  have hS₂_sub : ∀ r ∈ D.N, S₂ r ⊆ Finset.Icc 1 (D.a r) := by
    intro r hr
    by_cases hr0 : r = D.r₀
    · rw [hr0]; intro z hz
      simp only [S₂, Function.update_self, Finset.mem_singleton] at hz
      rw [hz]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · simp [S₂, Function.update_of_ne hr0, hSb_sub r (Finset.mem_erase.mpr ⟨hr0, hr⟩)]
  have hW₁_bound : (W_of D S₁ false).card + G.diam ≤ Fintype.card V + 1 := by
    rw [W_of_card D S₁ false hS₁_sub, D.hcard_V]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [← Finset.add_sum_erase D.N (fun r => (S₁ r).card) D.hr₀N,
        ← Finset.add_sum_erase D.N D.a D.hr₀N,
        ← Finset.add_sum_erase (D.N.erase D.r₀) D.a D.hr₁N']
    have hSr0 : (S₁ D.r₀).card = 2 := by
      simp only [S₁, Function.update_self]
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hsum_eq : ∑ r ∈ D.N.erase D.r₀, (S₁ r).card = ∑ r ∈ D.N.erase D.r₀, (S_base r).card :=
      Finset.sum_congr rfl fun r hr => by simp [S₁, Function.update_of_ne (Finset.mem_erase.mp hr).1]
    rw [hSr0, hsum_eq]; have := D.hdiam_le; omega
  have hW₂_bound : (W_of D S₂ true).card + G.diam ≤ Fintype.card V + 1 := by
    rw [W_of_card D S₂ true hS₂_sub, D.hcard_V]
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase D.N (fun r => (S₂ r).card) D.hr₀N,
        ← Finset.add_sum_erase D.N D.a D.hr₀N,
        ← Finset.add_sum_erase (D.N.erase D.r₀) D.a D.hr₁N']
    have hSr0 : (S₂ D.r₀).card = 1 := by simp [S₂]
    have hsum_eq : ∑ r ∈ D.N.erase D.r₀, (S₂ r).card = ∑ r ∈ D.N.erase D.r₀, (S_base r).card :=
      Finset.sum_congr rfl fun r hr => by simp [S₂, Function.update_of_ne (Finset.mem_erase.mp hr).1]
    rw [hSr0, hsum_eq]; have := D.hdiam_le; omega
  by_cases hres1 : IsMResolving G (W_of D S₁ false)
  · exact ⟨W_of D S₁ false, hres1, hW₁_bound⟩
  · by_cases hres2 : IsMResolving G (W_of D S₂ true)
    · exact ⟨W_of D S₂ true, hres2, hW₂_bound⟩
    · exfalso
      let W_rest := Finset.univ.filter (fun v => v ≠ D.c ∧ D.leg v ≠ D.r₀ ∧ D.depth v ∈ S_base (D.leg v))
      obtain ⟨v_top, hv_topL, hdv_top⟩ := D.hexists_at_depth D.hr₀N (D.a D.r₀) (by omega) le_rfl
      obtain ⟨v_one0, hv_one0L, hdv_one0⟩ := D.hexists_at_depth D.hr₀N 1 le_rfl (by omega)
      have hv_top_ne_one0 : v_top ≠ v_one0 := fun h => by
        have := congrArg D.depth h; rw [hdv_top, hdv_one0] at this; omega
      have hv_top_not_rest : v_top ∉ W_rest := by simp [W_rest, (D.hmem_legSet.mp hv_topL).2]
      have hv_one0_not_rest : v_one0 ∉ W_rest := by simp [W_rest, (D.hmem_legSet.mp hv_one0L).2]
      have hc_not_rest : D.c ∉ W_rest := by simp [W_rest]
      have hW₁_eq : W_of D S₁ false = insert v_one0 (insert v_top W_rest) := by
        ext w; simp only [mem_W_of, W_rest, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨hwc, hdw⟩)
          · simp at h
          · by_cases hlw : D.leg w = D.r₀
            · simp only [S₁, hlw, Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hdw
              rcases hdw with h1 | htop
              · exact Or.inl (D.huniq_same_leg 1 w v_one0 hwc (D.hmem_legSet.mp hv_one0L).1
                  (hlw.trans (D.hmem_legSet.mp hv_one0L).2.symm) h1 hdv_one0)
              · exact Or.inr (Or.inl (D.huniq_same_leg (D.a D.r₀) w v_top hwc (D.hmem_legSet.mp hv_topL).1
                  (hlw.trans (D.hmem_legSet.mp hv_topL).2.symm) htop hdv_top))
            · simp only [S₁, Function.update_of_ne hlw] at hdw
              exact Or.inr (Or.inr ⟨hwc, hlw, hdw⟩)
        · rintro (rfl | rfl | ⟨hwc, hlw, hdw⟩)
          · exact Or.inr ⟨(D.hmem_legSet.mp hv_one0L).1, by rw [hdv_one0, (D.hmem_legSet.mp hv_one0L).2]; simp [S₁]⟩
          · exact Or.inr ⟨(D.hmem_legSet.mp hv_topL).1, by rw [hdv_top, (D.hmem_legSet.mp hv_topL).2]; simp [S₁]⟩
          · exact Or.inr ⟨hwc, by simp [S₁, Function.update_of_ne hlw, hdw]⟩
      have hW₂_eq : W_of D S₂ true = insert D.c (insert v_top W_rest) := by
        ext w; simp only [mem_W_of, W_rest, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hwc, _⟩ | ⟨hwc, hdw⟩)
          · exact Or.inl hwc
          · by_cases hlw : D.leg w = D.r₀
            · simp only [S₂, hlw, Function.update_self, Finset.mem_singleton] at hdw
              exact Or.inr (Or.inl (D.huniq_same_leg (D.a D.r₀) w v_top hwc (D.hmem_legSet.mp hv_topL).1
                (hlw.trans (D.hmem_legSet.mp hv_topL).2.symm) hdw hdv_top))
            · simp only [S₂, Function.update_of_ne hlw] at hdw
              exact Or.inr (Or.inr ⟨hwc, hlw, hdw⟩)
        · rintro (rfl | rfl | ⟨hwc, hlw, hdw⟩)
          · exact Or.inl ⟨rfl, trivial⟩
          · exact Or.inr ⟨(D.hmem_legSet.mp hv_topL).1, by rw [hdv_top, (D.hmem_legSet.mp hv_topL).2]; simp [S₂]⟩
          · exact Or.inr ⟨hwc, by simp [S₂, Function.update_of_ne hlw, hdw]⟩
      have hW₁_val : (W_of D S₁ false).val = v_one0 ::ₘ v_top ::ₘ W_rest.val := by
        rw [hW₁_eq, Finset.insert_val_of_notMem (by simp [hv_top_ne_one0.symm, hv_one0_not_rest]),
            Finset.insert_val_of_notMem hv_top_not_rest]
      have hW₂_val : (W_of D S₂ true).val = D.c ::ₘ v_top ::ₘ W_rest.val := by
        rw [hW₂_eq, Finset.insert_val_of_notMem (by simp [(D.hmem_legSet.mp hv_topL).1.symm, hc_not_rest]),
            Finset.insert_val_of_notMem hv_top_not_rest]
      obtain ⟨w_one, hw_oneL, hdw_one⟩ :=
        D.hexists_at_depth (Finset.mem_erase.mp hm_oneN').2 1 le_rfl (D.ha_pos (Finset.mem_erase.mp hm_oneN').2)
      have hw_one_rest : w_one ∈ W_rest := by
        simp only [W_rest, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(D.hmem_legSet.mp hw_oneL).1,
               by rw [(D.hmem_legSet.mp hw_oneL).2]; exact (Finset.mem_erase.mp hm_oneN').1,
               by rw [hdw_one, (D.hmem_legSet.mp hw_oneL).2, hSb_one]; simp⟩
      have hW_rest_card_ge2 : 2 ≤ W_rest.card := by
        have hcard_eq : W_rest.card = ∑ r ∈ N', (S_base r).card := by
          have h1 := W_of_card D S₂ true hS₂_sub
          have h2 : (W_of D S₂ true).card = 2 + W_rest.card := by
            rw [hW₂_eq, Finset.card_insert_of_notMem (by simp [(D.hmem_legSet.mp hv_topL).1.symm, hc_not_rest]),
                Finset.card_insert_of_notMem hv_top_not_rest]; omega
          rw [← Finset.add_sum_erase D.N (fun r => (S₂ r).card) D.hr₀N] at h1
          have hSr0 : (S₂ D.r₀).card = 1 := by simp [S₂]
          have hse : ∑ r ∈ D.N.erase D.r₀, (S₂ r).card = ∑ r ∈ N', (S_base r).card :=
            Finset.sum_congr rfl fun r hr => by simp [S₂, Function.update_of_ne (Finset.mem_erase.mp hr).1]
          simp only [↓reduceIte] at h1
          omega
        rw [hcard_eq]
        let E := N'.filter (fun r => S_base r = ∅)
        have hE_le1 : E.card ≤ 1 := by
          rw [Finset.card_le_one]; intro x hx y hy
          exact hSb_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
            ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        let NE := N'.filter (fun r => ¬ S_base r = ∅)
        have hNE_card : 2 ≤ NE.card := by
          have hsum := Finset.card_filter_add_card_filter_not (s := N') (p := fun r => S_base r = ∅)
          change E.card + NE.card = N'.card at hsum; omega
        have hle : NE.card ≤ ∑ r ∈ N', (S_base r).card := by
          calc NE.card = ∑ _r ∈ NE, 1 := by simp
            _ ≤ ∑ r ∈ NE, (S_base r).card := Finset.sum_le_sum fun r hr =>
                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hr).2)
            _ ≤ ∑ r ∈ N', (S_base r).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        omega
      obtain ⟨ha₀_eq, hcount_depth⟩ := spider_case2_W2_forces D ha₁_lt_a₀ S_base hSb_inj
        S₂ rfl hS₂_sub W_rest rfl v_top hv_topL hdv_top w_one hw_one_rest hdw_one
        hW_rest_card_ge2 hW₂_eq hW₂_val hres2
      exact spider_case2_W1_contra D S_base hSb_inj hSb_sub S₁ rfl hS₁_sub W_rest rfl
        v_top hv_topL hdv_top v_one0 hv_one0L hdv_one0 w_one hw_one_rest hdw_one
        hW_rest_card_ge2 hW₁_eq hW₁_val ha₀_eq hcount_depth hres1

theorem spiders_bound : H1 := by
  intro V _ G hT hB1 hdeg4 hM
  classical
  obtain ⟨D⟩ := spider_extract G hT hB1 hdeg4 hM
  have hr₁N : D.r₁ ∈ D.N := (Finset.mem_erase.mp D.hr₁N').2
  have ha₁_le_a₀ : D.a D.r₁ ≤ D.a D.r₀ := D.hr₀_max D.r₁ hr₁N
  by_cases heq_top : D.a D.r₀ = D.a D.r₁
  · exact spider_case1 D heq_top
  · exact spider_case2 D (lt_of_le_of_ne ha₁_le_a₀ (Ne.symm heq_top))

end SpiderProof

/-- Main sub-reduction theorem for arxiv-1908.05879.R1.H2.R1.H2. -/
theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G hT hbranch hsparse W hW hmin
  let B : Set V := {v : V | 3 ≤ (G.neighborSet v).ncard}
  by_cases hB2 : 2 ≤ B.ncard
  · exact h2 V G hT hB2 hsparse W hW hmin
  · rcases hbranch with ⟨v, hv⟩ | h2'
    · have hvB : v ∈ B := by show 3 ≤ (G.neighborSet v).ncard; omega
      have hBpos : 0 < B.ncard := (Set.ncard_pos (Set.toFinite B)).mpr ⟨v, hvB⟩
      have hB1 : B.ncard = 1 := by omega
      obtain ⟨U, hU, hUbound⟩ := h1 V G hT hB1 ⟨v, hv⟩ ⟨W, hW⟩
      by_cases hle : W.card ≤ U.card
      · exact Or.inl (by omega)
      · exact Or.inr ⟨U, hU, by omega⟩
    · exact False.elim (hB2 h2')

end OMA.R_arxiv_1908_05879_R1_H2_R1_H2_R1
