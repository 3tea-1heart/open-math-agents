import OMAReductions.R_arxiv_1803_07450_R1

-- Step arxiv-1803.07450.R1.H2: hypothesis H2 of reduction arxiv-1803.07450.R1
-- Credit: @ordinarybob

/-!
# Equitable 4-choosability of total graphs for graphs of maximum degree 2

This file proves `OMA.R_arxiv_1803_07450_R1.H2`: for every finite simple graph `G` with
`G.maxDegree = 2`, the total graph `T(G)` is equitably 4-choosable.

## Proof structure (following Kaul, Mudrock, and Pelsmajer, arXiv:1803.07450)

1. **General equitable 4-choosability tools**:
   - Transfer along bijective graph homomorphisms (`eq4_of_hom_equiv`),
   - Greedy injective coloring for graphs of order at most 4 (`eq4_of_card_le_four`),
   - Generalized Pelsmajer extension lemma for removing `4 * m` vertices (`eq4_gpelsmajer`),
   - 4-element distinct-representative lemma (`lem_distinct4_pelsmajer`).
2. **3-choosability and equitable pairing of `C_6^2` (`K_{2,2,2}`)**:
   - `C_4` is 2-choosable (`c4_two_choosable`),
   - `C_6^2` is 3-choosable (`cyc6_three_choosable`), using Hall's marriage theorem in the
     disjoint-pairs case,
   - Any 4-assignment on `C_6^2` admits a proper coloring with at most two color classes of size 2
     (`cyc6_color_at_most_two_pairs`),
   - Any 4-assignment on `C_6^2 ⊔ C_6^2` admits a proper coloring with color classes of size at
     most 3 (`two_cyc6_color_le_three`).
3. **Induction on disjoint unions of path squares and cycle squares (`SUGraph q cs`)** with all
   cycle orders `n = 6` or `8 ≤ n`:
   - `q + cs.sum ≤ 4`: injective coloring,
   - `4 ≤ q`: peel 4 endpoints of `P_q^2` (`m = 1`),
   - `q ≤ 3` and some `n ∈ cs` has `8 ≤ n`: peel 8 consecutive vertices of `C_n^2` (`m = 2`),
     merging the remaining `P_{n-8}^2` into `P_q^2`,
   - `q ≤ 3` and all cycles have order 6: peel two copies of `C_6^2` (`m = 3`) if at least two
     exist, or color `C_6^2 ⊔ P_q^2` directly when only one cycle remains.
4. **Component decomposition of `G` with `∀ v, G.degree v ≤ 2`**:
   - Inductively peel a maximal simple path from any `G`-closed subset `S`, yielding either a
     path component `P_t` (whose total graph maps into `P_{2t-1}^2`) or a cycle component `C_t`
     (`t ≥ 3`, whose total graph maps into `C_{2t}^2`, where `2t = 6` or `8 ≤ 2t`).
-/

namespace OMA.P_arxiv_1803_07450_R1_H2

open OMA.S_arxiv_1803_07450

/-! ### Section 1: Equitable 4-choosability primitives -/

private def IsEq4Coloring {W : Type} [Fintype W] (H : SimpleGraph W)
    (L : W → Finset ℕ) (c : W → ℕ) : Prop :=
  (∀ w, c w ∈ L w) ∧
  (∀ a b, H.Adj a b → c a ≠ c b) ∧
  (∀ col : ℕ, (Finset.univ.filter fun w : W => c w = col).card ≤ (Fintype.card W + 3) / 4)

private def Eq4Choosable {W : Type} [Fintype W] (H : SimpleGraph W) : Prop :=
  ∀ L : W → Finset ℕ, (∀ w, 4 ≤ (L w).card) → ∃ c, IsEq4Coloring H L c

private lemma isEquitablyChoosable_of_eq4 {W : Type} [Fintype W] (H : SimpleGraph W)
    (h : Eq4Choosable H) : IsEquitablyChoosable H 4 := by
  classical
  intro L hL
  obtain ⟨c, hcL, hcP, hcE⟩ := h L (fun w => (hL w).ge)
  refine ⟨c, hcL, hcP, fun col => ?_⟩
  have hset : {w : W | c w = col} = ((Finset.univ.filter fun w : W => c w = col) : Set W) := by
    ext w
    simp
  rw [hset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  simpa [Nat.add_sub_assoc] using hcE col

private lemma eq4_of_hom_equiv {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (φ : W₁ ≃ W₂) (hhom : ∀ a b, H₁.Adj a b → H₂.Adj (φ a) (φ b))
    (h2 : Eq4Choosable H₂) : Eq4Choosable H₁ := by
  classical
  intro L hL
  obtain ⟨c, hcL, hcP, hcE⟩ := h2 (fun w₂ => L (φ.symm w₂)) (fun w₂ => hL (φ.symm w₂))
  refine ⟨fun w₁ => c (φ w₁), ?_, ?_, ?_⟩
  · intro w₁
    simpa using hcL (φ w₁)
  · intro a b hab
    exact hcP (φ a) (φ b) (hhom a b hab)
  · intro col
    have hcard_eq :
        (Finset.univ.filter fun w₁ : W₁ => c (φ w₁) = col).card =
        (Finset.univ.filter fun w₂ : W₂ => c w₂ = col).card := by
      refine Finset.card_bij (fun w₁ _ => φ w₁) ?_ ?_ ?_
      · intro w₁ hw₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ ⊢
        exact hw₁
      · intro a _ b _ hab
        exact φ.injective hab
      · intro w₂ hw₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
        exact ⟨φ.symm w₂, by simp [hw₂], by simp⟩
    rw [hcard_eq, Fintype.card_congr φ]
    exact hcE col

private lemma eq4_of_card_le_four {W : Type} [Fintype W] (H : SimpleGraph W)
    (hle : Fintype.card W ≤ 4) : Eq4Choosable H := by
  classical
  intro L hL
  set N := Fintype.card W
  let e : Fin N ≃ W := (Fintype.equivFin W).symm
  have hind : ∀ m : ℕ, (hm : m ≤ N) →
      ∃ c : Fin m → ℕ,
        (∀ i : Fin m, c i ∈ L (e ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)) ∧
        Function.Injective c := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hcL, hcinj⟩ := ih (Nat.le_of_succ_le hm)
      let used : Finset ℕ := Finset.univ.image c
      have hused_card : used.card ≤ m :=
        Finset.card_image_le.trans (by simp)
      let w0 : W := e ⟨m, hm⟩
      have hne : (L w0 \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : L w0 ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hc4 : 4 ≤ m := (hL w0).trans ((Finset.card_le_card hsub).trans hused_card)
        omega
      obtain ⟨col, hcol⟩ := hne
      rw [Finset.mem_sdiff] at hcol
      let c' : Fin (m + 1) → ℕ := fun i =>
        if h : i.1 < m then c ⟨i.1, h⟩ else col
      refine ⟨c', ?_, ?_⟩
      · intro i
        simp only [c']
        split_ifs with h
        · exact hcL ⟨i.1, h⟩
        · have him : i.1 = m := by have := i.isLt; omega
          have hfin : (⟨i.1, lt_of_lt_of_le i.isLt hm⟩ : Fin N) = ⟨m, hm⟩ := Fin.ext him
          simpa [w0, hfin] using hcol.1
      · intro i j hij
        simp only [c'] at hij
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact Fin.ext (congrArg (fun x : Fin m => x.1) (hcinj hij))
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact False.elim (hcol.2 (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩))
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact False.elim (hcol.2 (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩))
        · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  obtain ⟨c0, hc0L, hc0inj⟩ := hind N le_rfl
  let c : W → ℕ := fun w => c0 (e.symm w)
  have hcinj : Function.Injective c := hc0inj.comp e.symm.injective
  refine ⟨c, ?_, ?_, ?_⟩
  · intro w
    have := hc0L (e.symm w)
    have heq : (⟨(e.symm w).1, (e.symm w).isLt⟩ : Fin N) = e.symm w := by ext; rfl
    simpa [c, heq] using this
  · intro a b hab hEq
    exact hab.ne (hcinj hEq)
  · intro col
    by_cases hne : ∃ w : W, c w = col
    · obtain ⟨w, hw⟩ := hne
      have hsub : (Finset.univ.filter fun x : W => c x = col) ⊆ {w} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
        exact hcinj (hx.trans hw.symm)
      have hcard1 : (Finset.univ.filter fun x : W => c x = col).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
      omega
    · have hemp : (Finset.univ.filter fun x : W => c x = col) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hx
        exact hne ⟨x, hx⟩
      rw [hemp]
      simp

private lemma eq4_gpelsmajer {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (L : W → Finset ℕ) (S : Finset W) (m : ℕ)
    (hScard : S.card = 4 * m)
    (c₀ : {w : W // w ∉ S} → ℕ)
    (hc₀ : IsEq4Coloring (H.induce {w : W | w ∉ S}) (fun u => L u.1) c₀)
    (c₁ : {w : W // w ∈ S} → ℕ)
    (hc₁L : ∀ x : {w : W // w ∈ S}, c₁ x ∈ L x.1)
    (hc₁cross : ∀ (x : {w : W // w ∈ S}) (u : {w : W // w ∉ S}), H.Adj x.1 u.1 → c₁ x ≠ c₀ u)
    (hc₁in : ∀ x y : {w : W // w ∈ S}, H.Adj x.1 y.1 → c₁ x ≠ c₁ y)
    (hc₁E : ∀ col : ℕ, (Finset.univ.filter fun x : {w : W // w ∈ S} => c₁ x = col).card ≤ m) :
    ∃ c, IsEq4Coloring H L c := by
  classical
  let c : W → ℕ := fun w => if hw : w ∈ S then c₁ ⟨w, hw⟩ else c₀ ⟨w, hw⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro w
    simp only [c]
    split_ifs with hw
    · exact hc₁L ⟨w, hw⟩
    · exact hc₀.1 ⟨w, hw⟩
  · intro a b hab
    simp only [c]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp only [ha, hb, ↓reduceDIte]
      exact hc₁in ⟨a, ha⟩ ⟨b, hb⟩ hab
    · simp only [ha, hb, ↓reduceDIte]
      exact hc₁cross ⟨a, ha⟩ ⟨b, hb⟩ hab
    · simp only [ha, hb, ↓reduceDIte]
      exact (hc₁cross ⟨b, hb⟩ ⟨a, ha⟩ hab.symm).symm
    · simp only [ha, hb, ↓reduceDIte]
      exact hc₀.2.1 ⟨a, ha⟩ ⟨b, hb⟩ hab
  · intro col
    have hsplit :
        (Finset.univ.filter fun w : W => c w = col).card =
        (Finset.univ.filter fun x : {w : W // w ∈ S} => c₁ x = col).card +
        (Finset.univ.filter fun u : {w : W // w ∉ S} => c₀ u = col).card := by
      have h1 : (Finset.univ.filter fun w : W => c w = col) =
          (Finset.univ.filter fun w : W => w ∈ S ∧ c w = col) ∪
          (Finset.univ.filter fun w : W => w ∉ S ∧ c w = col) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        tauto
      have hdisj : Disjoint
          (Finset.univ.filter fun w : W => w ∈ S ∧ c w = col)
          (Finset.univ.filter fun w : W => w ∉ S ∧ c w = col) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
        exact hw2.1 hw1.1
      rw [h1, Finset.card_union_of_disjoint hdisj]
      congr 1
      · refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2.1⟩) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          simpa [c, hw.1] using hw.2
        · intro a _ b _ hab
          exact congrArg Subtype.val hab
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨x.1, by simp [c, x.2, hx], by ext; rfl⟩
      · refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2.1⟩) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          simpa [c, hw.1] using hw.2
        · intro a _ b _ hab
          exact congrArg Subtype.val hab
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨u.1, by simp [c, u.2, hu], by ext; rfl⟩
    have hcard_compl : Fintype.card {w : W // w ∉ S} = Fintype.card W - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hSle : S.card ≤ Fintype.card W := Finset.card_le_univ S
    have htot : Fintype.card {w : W // w ∉ S} + 4 * m = Fintype.card W := by omega
    have hdiv : (Fintype.card {w : W // w ∉ S} + 3) / 4 + m = (Fintype.card W + 3) / 4 := by
      have : Fintype.card W + 3 = (Fintype.card {w : W // w ∉ S} + 3) + m * 4 := by omega
      rw [this, Nat.add_mul_div_right _ _ (by decide : 0 < 4)]
    have hc1 := hc₁E col
    have hc0 : (Finset.univ.filter fun u : {w : W // w ∉ S} => c₀ u = col).card ≤
        (Fintype.card {w : W // w ∉ S} + 3) / 4 := hc₀.2.2 col
    omega

private lemma lem_distinct4_pelsmajer (A₀ A₁ A₂ A₃ : Finset ℕ)
    (h0 : 1 ≤ A₀.card) (h1 : 2 ≤ A₁.card) (h2 : 3 ≤ A₂.card) (h3 : 3 ≤ A₃.card)
    (hne : 4 ≤ A₃.card ∨ A₂ ≠ A₃) :
    ∃ c₀ c₁ c₂ c₃ : ℕ,
      c₀ ∈ A₀ ∧ c₁ ∈ A₁ ∧ c₂ ∈ A₂ ∧ c₃ ∈ A₃ ∧
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ := by
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < A₀.card)
  have h1' : 0 < (A₁.erase c₀).card := by
    have := Finset.card_erase_le (a := c₀) (s := A₁)
    have := Finset.pred_card_le_card_erase (a := c₀) (s := A₁)
    omega
  obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp h1'
  obtain ⟨hc10, hc1A⟩ := Finset.mem_erase.mp hc₁
  let B₂ := (A₂.erase c₀).erase c₁
  let B₃ := (A₃.erase c₀).erase c₁
  have hB₂ : 1 ≤ B₂.card := by
    have ha := Finset.pred_card_le_card_erase (a := c₀) (s := A₂)
    have hb := Finset.pred_card_le_card_erase (a := c₁) (s := A₂.erase c₀)
    change 1 ≤ ((A₂.erase c₀).erase c₁).card
    omega
  have hB₃ : 1 ≤ B₃.card := by
    have ha := Finset.pred_card_le_card_erase (a := c₀) (s := A₃)
    have hb := Finset.pred_card_le_card_erase (a := c₁) (s := A₃.erase c₀)
    change 1 ≤ ((A₃.erase c₀).erase c₁).card
    omega
  have hex : ∃ c₂ ∈ B₂, ∃ c₃ ∈ B₃, c₂ ≠ c₃ := by
    by_cases hB32 : 2 ≤ B₃.card
    · obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp (by omega : 0 < B₂.card)
      have hB3' : 0 < (B₃.erase c₂).card := by
        have hp := Finset.pred_card_le_card_erase (a := c₂) (s := B₃)
        omega
      obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp hB3'
      obtain ⟨h32, hc3B⟩ := Finset.mem_erase.mp hc₃
      exact ⟨c₂, hc₂, c₃, hc3B, h32.symm⟩
    · by_cases hB22 : 2 ≤ B₂.card
      · obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp (by omega : 0 < B₃.card)
        have hB2' : 0 < (B₂.erase c₃).card := by
          have hp := Finset.pred_card_le_card_erase (a := c₃) (s := B₂)
          omega
        obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp hB2'
        obtain ⟨h23, hc2B⟩ := Finset.mem_erase.mp hc₂
        exact ⟨c₂, hc2B, c₃, hc₃, h23⟩
      · have hB3_eq1 : B₃.card = 1 := by omega
        have hB2_eq1 : B₂.card = 1 := by omega
        have hA3_lt4 : A₃.card ≤ 3 := by
          have ha := Finset.pred_card_le_card_erase (a := c₀) (s := A₃)
          have hb := Finset.pred_card_le_card_erase (a := c₁) (s := A₃.erase c₀)
          have hbe : ((A₃.erase c₀).erase c₁).card = 1 := hB3_eq1
          omega
        have hA2_ne_A3 : A₂ ≠ A₃ := by
          rcases hne with h4 | hne'
          · omega
          · exact hne'
        have hc0A2 : c₀ ∈ A₂ := by
          by_contra hc0n
          have he1 : A₂.erase c₀ = A₂ := Finset.erase_eq_of_notMem hc0n
          have hp := Finset.pred_card_le_card_erase (a := c₁) (s := A₂.erase c₀)
          rw [he1] at hp
          have hB2eq : (A₂.erase c₁).card = 1 := by simpa [B₂, he1] using hB2_eq1
          omega
        have hc1A2 : c₁ ∈ A₂ := by
          by_contra hc1n
          have h1n : c₁ ∉ A₂.erase c₀ := fun h => hc1n (Finset.mem_of_mem_erase h)
          have he2 : B₂ = A₂.erase c₀ := Finset.erase_eq_of_notMem h1n
          have hp := Finset.pred_card_le_card_erase (a := c₀) (s := A₂)
          rw [← he2] at hp
          omega
        have hc0A3 : c₀ ∈ A₃ := by
          by_contra hc0n
          have he1 : A₃.erase c₀ = A₃ := Finset.erase_eq_of_notMem hc0n
          have hp := Finset.pred_card_le_card_erase (a := c₁) (s := A₃.erase c₀)
          rw [he1] at hp
          have hB3eq : (A₃.erase c₁).card = 1 := by simpa [B₃, he1] using hB3_eq1
          omega
        have hc1A3 : c₁ ∈ A₃ := by
          by_contra hc1n
          have h1n : c₁ ∉ A₃.erase c₀ := fun h => hc1n (Finset.mem_of_mem_erase h)
          have he2 : B₃ = A₃.erase c₀ := Finset.erase_eq_of_notMem h1n
          have hp := Finset.pred_card_le_card_erase (a := c₀) (s := A₃)
          rw [← he2] at hp
          omega
        obtain ⟨c₂, hc₂⟩ := Finset.card_eq_one.mp hB2_eq1
        obtain ⟨c₃, hc₃⟩ := Finset.card_eq_one.mp hB3_eq1
        refine ⟨c₂, by rw [hc₂]; simp, c₃, by rw [hc₃]; simp, ?_⟩
        intro heq
        apply hA2_ne_A3
        ext x
        by_cases hx0 : x = c₀
        · subst hx0; simp [hc0A2, hc0A3]
        · by_cases hx1 : x = c₁
          · subst hx1; simp [hc1A2, hc1A3]
          · have h2m : x ∈ B₂ ↔ x ∈ A₂ := by simp [B₂, hx0, hx1]
            have h3m : x ∈ B₃ ↔ x ∈ A₃ := by simp [B₃, hx0, hx1]
            rw [← h2m, ← h3m, hc₂, hc₃, heq]
  obtain ⟨c₂, hc₂, c₃, hc₃, h23⟩ := hex
  obtain ⟨hc21, hc2'⟩ := Finset.mem_erase.mp hc₂
  obtain ⟨hc20, hc2A⟩ := Finset.mem_erase.mp hc2'
  obtain ⟨hc31, hc3'⟩ := Finset.mem_erase.mp hc₃
  obtain ⟨hc30, hc3A⟩ := Finset.mem_erase.mp hc3'
  exact ⟨c₀, c₁, c₂, c₃, hc₀, hc1A, hc2A, hc3A,
    hc10.symm, hc20.symm, hc30.symm, hc21.symm, hc31.symm, h23⟩

/-! ### Section 2: 3-choosability and equitable pairing of `C_6^2` (`K_{2,2,2}`) -/

private def Cyc6 : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ a.1 % 3 ≠ b.1 % 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma c4_two_choosable (X₀ X₁ Y₀ Y₁ : Finset ℕ)
    (hX₀ : 2 ≤ X₀.card) (hX₁ : 2 ≤ X₁.card) (hY₀ : 2 ≤ Y₀.card) (hY₁ : 2 ≤ Y₁.card) :
    ∃ cx₀ cx₁ cy₀ cy₁ : ℕ,
      cx₀ ∈ X₀ ∧ cx₁ ∈ X₁ ∧ cy₀ ∈ Y₀ ∧ cy₁ ∈ Y₁ ∧
      cx₀ ≠ cy₀ ∧ cx₀ ≠ cy₁ ∧ cx₁ ≠ cy₀ ∧ cx₁ ≠ cy₁ := by
  by_cases hinter : (X₀ ∩ X₁).Nonempty
  · obtain ⟨c, hc⟩ := hinter
    rw [Finset.mem_inter] at hc
    have h0' : 0 < (Y₀.erase c).card := by
      have := Finset.pred_card_le_card_erase (a := c) (s := Y₀); omega
    have h1' : 0 < (Y₁.erase c).card := by
      have := Finset.pred_card_le_card_erase (a := c) (s := Y₁); omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp h0'
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp h1'
    obtain ⟨hy0c, hy0Y⟩ := Finset.mem_erase.mp hy₀
    obtain ⟨hy1c, hy1Y⟩ := Finset.mem_erase.mp hy₁
    exact ⟨c, c, y₀, y₁, hc.1, hc.2, hy0Y, hy1Y, hy0c.symm, hy1c.symm, hy0c.symm, hy1c.symm⟩
  · have hdisj : Disjoint X₀ X₁ := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hinter)
    obtain ⟨a₀, ha₀, a₁, ha₁, ha01⟩ := Finset.one_lt_card.mp (by omega : 1 < X₀.card)
    obtain ⟨b₀, hb₀, b₁, hb₁, hb01⟩ := Finset.one_lt_card.mp (by omega : 1 < X₁.card)
    have huniq : ∀ {Y : Finset ℕ} {a a' b b' : ℕ},
        2 ≤ Y.card → a ∈ X₀ → a' ∈ X₀ → b ∈ X₁ → b' ∈ X₁ →
        Y ⊆ {a, b} → Y ⊆ {a', b'} → a = a' ∧ b = b' := by
      intro Y a a' b b' hY ha ha' hb hb' hsub1 hsub2
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
      have ha'b' : a' ≠ b' := fun h => Finset.disjoint_left.mp hdisj ha' (h ▸ hb')
      have heq1 : Y = {a, b} := Finset.eq_of_subset_of_card_le hsub1
        (by rw [Finset.card_pair hab]; exact hY)
      have heq2 : Y = {a', b'} := Finset.eq_of_subset_of_card_le hsub2
        (by rw [Finset.card_pair ha'b']; exact hY)
      have hpair : ({a, b} : Finset ℕ) = {a', b'} := heq1.symm.trans heq2
      have ha_in : a ∈ ({a', b'} : Finset ℕ) := by rw [← hpair]; simp
      have hb_in : b ∈ ({a', b'} : Finset ℕ) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
      rcases ha_in with rfl | rfl
      · rcases hb_in with hba' | rfl
        · exact False.elim (Finset.disjoint_left.mp hdisj ha' (hba' ▸ hb))
        · exact ⟨rfl, rfl⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj ha hb')
    have hgood : ∃ a ∈ X₀, ∃ b ∈ X₁, ¬ Y₀ ⊆ {a, b} ∧ ¬ Y₁ ⊆ {a, b} := by
      by_contra hall
      push Not at hall
      have h1 : Y₀ ⊆ {a₀, b₀} ∨ Y₁ ⊆ {a₀, b₀} := by
        have := hall a₀ ha₀ b₀ hb₀; tauto
      have h2 : Y₀ ⊆ {a₀, b₁} ∨ Y₁ ⊆ {a₀, b₁} := by
        have := hall a₀ ha₀ b₁ hb₁; tauto
      have h3 : Y₀ ⊆ {a₁, b₀} ∨ Y₁ ⊆ {a₁, b₀} := by
        have := hall a₁ ha₁ b₀ hb₀; tauto
      rcases h1 with h10 | h11 <;> rcases h2 with h20 | h21 <;> rcases h3 with h30 | h31
      · exact hb01 (huniq hY₀ ha₀ ha₀ hb₀ hb₁ h10 h20).2
      · exact hb01 (huniq hY₀ ha₀ ha₀ hb₀ hb₁ h10 h20).2
      · exact ha01 (huniq hY₀ ha₀ ha₁ hb₀ hb₀ h10 h30).1
      · exact ha01 (huniq hY₁ ha₀ ha₁ hb₁ hb₀ h21 h31).1
      · exact ha01 (huniq hY₀ ha₀ ha₁ hb₁ hb₀ h20 h30).1
      · exact ha01 (huniq hY₁ ha₀ ha₁ hb₀ hb₀ h11 h31).1
      · exact hb01 (huniq hY₁ ha₀ ha₀ hb₀ hb₁ h11 h21).2
      · exact hb01 (huniq hY₁ ha₀ ha₀ hb₀ hb₁ h11 h21).2
    obtain ⟨a, ha, b, hb, hY0n, hY1n⟩ := hgood
    obtain ⟨y₀, hy0Y, hy0n⟩ := Finset.not_subset.mp hY0n
    obtain ⟨y₁, hy1Y, hy1n⟩ := Finset.not_subset.mp hY1n
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy0n hy1n
    exact ⟨a, b, y₀, y₁, ha, hb, hy0Y, hy1Y, Ne.symm hy0n.1, Ne.symm hy1n.1, Ne.symm hy0n.2, Ne.symm hy1n.2⟩

private lemma cyc6_three_choosable (L : Fin 6 → Finset ℕ) (hL : ∀ i, 3 ≤ (L i).card) :
    ∃ c : Fin 6 → ℕ, (∀ i, c i ∈ L i) ∧ (∀ a b, Cyc6.Adj a b → c a ≠ c b) := by
  classical
  by_cases h03 : (L 0 ∩ L 3).Nonempty
  · obtain ⟨col, hcol⟩ := h03
    rw [Finset.mem_inter] at hcol
    have hcard : ∀ i : Fin 6, 2 ≤ ((L i).erase col).card := fun i => by
      have := Finset.pred_card_le_card_erase (a := col) (s := L i)
      have := hL i; omega
    obtain ⟨c1, c4, c2, c5, h1, h4, h2, h5, h12, h15, h42, h45⟩ :=
      c4_two_choosable _ _ _ _ (hcard 1) (hcard 4) (hcard 2) (hcard 5)
    obtain ⟨h10, h1L⟩ := Finset.mem_erase.mp h1
    obtain ⟨h40, h4L⟩ := Finset.mem_erase.mp h4
    obtain ⟨h20, h2L⟩ := Finset.mem_erase.mp h2
    obtain ⟨h50, h5L⟩ := Finset.mem_erase.mp h5
    let c : Fin 6 → ℕ := ![col, c1, c2, col, c4, c5]
    refine ⟨c, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [c, hcol.1, hcol.2, h1L, h2L, h4L, h5L]
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [Cyc6, c] at hab ⊢ <;>
        first | exact h10.symm | exact h20.symm | exact h40.symm | exact h50.symm
              | exact h10 | exact h20 | exact h40 | exact h50
              | exact h12 | exact h15 | exact h42 | exact h45
              | exact h12.symm | exact h15.symm | exact h42.symm | exact h45.symm
  · by_cases h14 : (L 1 ∩ L 4).Nonempty
    · obtain ⟨col, hcol⟩ := h14
      rw [Finset.mem_inter] at hcol
      have hcard : ∀ i : Fin 6, 2 ≤ ((L i).erase col).card := fun i => by
        have := Finset.pred_card_le_card_erase (a := col) (s := L i)
        have := hL i; omega
      obtain ⟨c0, c3, c2, c5, h0, h3, h2, h5, h02, h05, h32, h35⟩ :=
        c4_two_choosable _ _ _ _ (hcard 0) (hcard 3) (hcard 2) (hcard 5)
      obtain ⟨h01, h0L⟩ := Finset.mem_erase.mp h0
      obtain ⟨h31, h3L⟩ := Finset.mem_erase.mp h3
      obtain ⟨h21, h2L⟩ := Finset.mem_erase.mp h2
      obtain ⟨h51, h5L⟩ := Finset.mem_erase.mp h5
      let c : Fin 6 → ℕ := ![c0, col, c2, c3, col, c5]
      refine ⟨c, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [c, hcol.1, hcol.2, h0L, h2L, h3L, h5L]
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [Cyc6, c] at hab ⊢ <;>
          first | exact h01.symm | exact h21.symm | exact h31.symm | exact h51.symm
                | exact h01 | exact h21 | exact h31 | exact h51
                | exact h02 | exact h05 | exact h32 | exact h35
                | exact h02.symm | exact h05.symm | exact h32.symm | exact h35.symm
    · by_cases h25 : (L 2 ∩ L 5).Nonempty
      · obtain ⟨col, hcol⟩ := h25
        rw [Finset.mem_inter] at hcol
        have hcard : ∀ i : Fin 6, 2 ≤ ((L i).erase col).card := fun i => by
          have := Finset.pred_card_le_card_erase (a := col) (s := L i)
          have := hL i; omega
        obtain ⟨c0, c3, c1, c4, h0, h3, h1, h4, h01, h04, h31, h34⟩ :=
          c4_two_choosable _ _ _ _ (hcard 0) (hcard 3) (hcard 1) (hcard 4)
        obtain ⟨h02, h0L⟩ := Finset.mem_erase.mp h0
        obtain ⟨h32, h3L⟩ := Finset.mem_erase.mp h3
        obtain ⟨h12, h1L⟩ := Finset.mem_erase.mp h1
        obtain ⟨h42, h4L⟩ := Finset.mem_erase.mp h4
        let c : Fin 6 → ℕ := ![c0, c1, col, c3, c4, col]
        refine ⟨c, ?_, ?_⟩
        · intro i; fin_cases i <;> simp [c, hcol.1, hcol.2, h0L, h1L, h3L, h4L]
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp [Cyc6, c] at hab ⊢ <;>
            first | exact h02.symm | exact h12.symm | exact h32.symm | exact h42.symm
                  | exact h02 | exact h12 | exact h32 | exact h42
                  | exact h01 | exact h04 | exact h31 | exact h34
                  | exact h01.symm | exact h04.symm | exact h31.symm | exact h34.symm
      · have hd03 : Disjoint (L 0) (L 3) := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.not_nonempty_iff_eq_empty.mp h03)
        have hd14 : Disjoint (L 1) (L 4) := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.not_nonempty_iff_eq_empty.mp h14)
        have hd25 : Disjoint (L 2) (L 5) := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.not_nonempty_iff_eq_empty.mp h25)
        have hhall : ∀ U : Finset (Fin 6), U.card ≤ (U.biUnion L).card := by
          intro U
          by_cases hU3 : U.card ≤ 3
          · rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
            · simp
            · exact hU3.trans ((hL u).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem L hu)))
          · have hpair : ((0 : Fin 6) ∈ U ∧ (3 : Fin 6) ∈ U) ∨
                ((1 : Fin 6) ∈ U ∧ (4 : Fin 6) ∈ U) ∨
                ((2 : Fin 6) ∈ U ∧ (5 : Fin 6) ∈ U) := by
              by_contra hnone
              push Not at hnone
              have hcard_le : U.card ≤
                  (U ∩ ({0, 3} : Finset (Fin 6))).card +
                  (U ∩ ({1, 4} : Finset (Fin 6))).card +
                  (U ∩ ({2, 5} : Finset (Fin 6))).card := by
                have hcov : U ⊆ (U ∩ {0, 3}) ∪ (U ∩ {1, 4}) ∪ (U ∩ {2, 5}) := by
                  intro x hx
                  fin_cases x <;> dsimp at hx <;> simp [hx]
                calc U.card ≤ ((U ∩ {0, 3}) ∪ (U ∩ {1, 4}) ∪ (U ∩ {2, 5})).card :=
                      Finset.card_le_card hcov
                  _ ≤ ((U ∩ {0, 3}) ∪ (U ∩ {1, 4})).card + (U ∩ {2, 5}).card :=
                      Finset.card_union_le _ _
                  _ ≤ (U ∩ {0, 3}).card + (U ∩ {1, 4}).card + (U ∩ {2, 5}).card :=
                      Nat.add_le_add_right (Finset.card_union_le _ _) _
              have hc1 : (U ∩ ({0, 3} : Finset (Fin 6))).card ≤ 1 := by
                by_cases h0 : (0 : Fin 6) ∈ U
                · have h3 : (3 : Fin 6) ∉ U := hnone.1 h0
                  have hsub : U ∩ {0, 3} ⊆ {0} := by
                    intro x hx; simp only [Finset.mem_inter, Finset.mem_insert,
                      Finset.mem_singleton] at hx ⊢
                    rcases hx.2 with h | h
                    · exact h
                    · exact absurd (h ▸ hx.1) h3
                  exact (Finset.card_le_card hsub).trans (by simp)
                · have hsub : U ∩ {0, 3} ⊆ {3} := by
                    intro x hx; simp only [Finset.mem_inter, Finset.mem_insert,
                      Finset.mem_singleton] at hx ⊢
                    rcases hx.2 with h | h
                    · exact absurd (h ▸ hx.1) h0
                    · exact h
                  exact (Finset.card_le_card hsub).trans (by simp)
              have hc2 : (U ∩ ({1, 4} : Finset (Fin 6))).card ≤ 1 := by
                by_cases h1 : (1 : Fin 6) ∈ U
                · have h4 : (4 : Fin 6) ∉ U := hnone.2.1 h1
                  have hsub : U ∩ {1, 4} ⊆ {1} := by
                    intro x hx; simp only [Finset.mem_inter, Finset.mem_insert,
                      Finset.mem_singleton] at hx ⊢
                    rcases hx.2 with h | h
                    · exact h
                    · exact absurd (h ▸ hx.1) h4
                  exact (Finset.card_le_card hsub).trans (by simp)
                · have hsub : U ∩ {1, 4} ⊆ {4} := by
                    intro x hx; simp only [Finset.mem_inter, Finset.mem_insert,
                      Finset.mem_singleton] at hx ⊢
                    rcases hx.2 with h | h
                    · exact absurd (h ▸ hx.1) h1
                    · exact h
                  exact (Finset.card_le_card hsub).trans (by simp)
              have hc3 : (U ∩ ({2, 5} : Finset (Fin 6))).card ≤ 1 := by
                by_cases h2 : (2 : Fin 6) ∈ U
                · have h5 : (5 : Fin 6) ∉ U := hnone.2.2 h2
                  have hsub : U ∩ {2, 5} ⊆ {2} := by
                    intro x hx; simp only [Finset.mem_inter, Finset.mem_insert,
                      Finset.mem_singleton] at hx ⊢
                    rcases hx.2 with h | h
                    · exact h
                    · exact absurd (h ▸ hx.1) h5
                  exact (Finset.card_le_card hsub).trans (by simp)
                · have hsub : U ∩ {2, 5} ⊆ {5} := by
                    intro x hx; simp only [Finset.mem_inter, Finset.mem_insert,
                      Finset.mem_singleton] at hx ⊢
                    rcases hx.2 with h | h
                    · exact absurd (h ▸ hx.1) h2
                    · exact h
                  exact (Finset.card_le_card hsub).trans (by simp)
              omega
            have hU6 : U.card ≤ 6 := (Finset.card_le_univ U).trans (by simp)
            rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hsub : L 0 ∪ L 3 ⊆ U.biUnion L := Finset.union_subset
                (Finset.subset_biUnion_of_mem L ha) (Finset.subset_biUnion_of_mem L hb)
              have h6 : 6 ≤ (L 0 ∪ L 3).card := by
                rw [Finset.card_union_of_disjoint hd03]; have := hL 0; have := hL 3; omega
              exact hU6.trans (h6.trans (Finset.card_le_card hsub))
            · have hsub : L 1 ∪ L 4 ⊆ U.biUnion L := Finset.union_subset
                (Finset.subset_biUnion_of_mem L ha) (Finset.subset_biUnion_of_mem L hb)
              have h6 : 6 ≤ (L 1 ∪ L 4).card := by
                rw [Finset.card_union_of_disjoint hd14]; have := hL 1; have := hL 4; omega
              exact hU6.trans (h6.trans (Finset.card_le_card hsub))
            · have hsub : L 2 ∪ L 5 ⊆ U.biUnion L := Finset.union_subset
                (Finset.subset_biUnion_of_mem L ha) (Finset.subset_biUnion_of_mem L hb)
              have h6 : 6 ≤ (L 2 ∪ L 5).card := by
                rw [Finset.card_union_of_disjoint hd25]; have := hL 2; have := hL 5; omega
              exact hU6.trans (h6.trans (Finset.card_le_card hsub))
        obtain ⟨f, hfinj, hfmem⟩ :=
          (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hhall
        exact ⟨f, hfmem, fun a b hab heq => hab.1 (hfinj heq)⟩

private lemma cyc6_color_count_le_two {c : Fin 6 → ℕ}
    (hprop : ∀ a b, Cyc6.Adj a b → c a ≠ c b) (col : ℕ) :
    (Finset.univ.filter fun i : Fin 6 => c i = col).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (Finset.univ.filter fun i : Fin 6 => c i = col).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun i : Fin 6 => c i = col).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have hmod : a.1 % 3 = b.1 % 3 := by
    by_contra hne
    exact hprop a b ⟨hab, hne⟩ (ha.trans hb.symm)
  have hsub : (Finset.univ.filter fun i : Fin 6 => c i = col) ⊆ {a, b} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra hxab
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxab
    have hxa : x.1 % 3 = a.1 % 3 := by
      by_contra hne
      exact hprop x a ⟨hxab.1, hne⟩ (hx.trans ha.symm)
    omega
  have hle2 : (Finset.univ.filter fun i : Fin 6 => c i = col).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  omega

private lemma cyc6_color_at_most_two_pairs (L : Fin 6 → Finset ℕ) (hL : ∀ i, 4 ≤ (L i).card) :
    ∃ (c : Fin 6 → ℕ) (C : Finset ℕ),
      (∀ i, c i ∈ L i) ∧
      (∀ a b, Cyc6.Adj a b → c a ≠ c b) ∧
      C.card ≤ 2 ∧
      (∀ col, col ∉ C → (Finset.univ.filter fun i : Fin 6 => c i = col).card ≤ 1) := by
  classical
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by have := hL 0; omega : 0 < (L 0).card)
  let L' : Fin 6 → Finset ℕ := fun i => if i = 0 then L 0 else (L i).erase c₀
  have hL' : ∀ i, 3 ≤ (L' i).card := by
    intro i
    simp only [L']
    split_ifs
    · have := hL 0; omega
    · have := Finset.pred_card_le_card_erase (a := c₀) (s := L i)
      have := hL i; omega
  obtain ⟨c', hc'L, hc'P⟩ := cyc6_three_choosable L' hL'
  let c : Fin 6 → ℕ := fun i => if i = 0 then c₀ else c' i
  have hcL : ∀ i, c i ∈ L i := by
    intro i
    simp only [c]
    split_ifs with hi
    · subst hi; exact hc₀
    · exact Finset.mem_of_mem_erase (by simpa [L', hi] using hc'L i)
  have hc0_ne : ∀ i : Fin 6, i ≠ 0 → c i ≠ c₀ := by
    intro i hi
    simp only [c, hi, ↓reduceIte]
    exact (Finset.mem_erase.mp (by simpa [L', hi] using hc'L i)).1
  have hcP : ∀ a b, Cyc6.Adj a b → c a ≠ c b := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      exact (hc0_ne b hab.1.symm).symm
    · by_cases hb : b = 0
      · subst hb
        exact hc0_ne a hab.1
      · simpa [c, ha, hb] using hc'P a b hab
  let C : Finset ℕ := {c 1, c 2}
  refine ⟨c, C, hcL, hcP, Finset.card_le_two, ?_⟩
  intro col hcol
  by_contra hgt
  have h2 : 1 < (Finset.univ.filter fun i : Fin 6 => c i = col).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have hmod : a.1 % 3 = b.1 % 3 := by
    by_contra hne
    exact hcP a b ⟨hab, hne⟩ (ha.trans hb.symm)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hc0_ne b hab.symm (hb.trans ha.symm)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hc0_ne a hab (ha.trans hb.symm)
  have hcolC : col ∈ C := by
    simp only [C, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> simp at hab hmod ha0 hb0
    · exact Or.inl ha.symm
    · exact Or.inr ha.symm
    · exact Or.inl hb.symm
    · exact Or.inr hb.symm
  exact hcol hcolC

private lemma two_cyc6_color_le_three (L₁ L₂ : Fin 6 → Finset ℕ)
    (hL₁ : ∀ i, 4 ≤ (L₁ i).card) (hL₂ : ∀ i, 4 ≤ (L₂ i).card) :
    ∃ c₁ c₂ : Fin 6 → ℕ,
      (∀ i, c₁ i ∈ L₁ i) ∧ (∀ a b, Cyc6.Adj a b → c₁ a ≠ c₁ b) ∧
      (∀ i, c₂ i ∈ L₂ i) ∧ (∀ a b, Cyc6.Adj a b → c₂ a ≠ c₂ b) ∧
      ∀ col : ℕ,
        (Finset.univ.filter fun i : Fin 6 => c₁ i = col).card +
        (Finset.univ.filter fun i : Fin 6 => c₂ i = col).card ≤ 3 := by
  classical
  obtain ⟨c₁, C, hc1L, hc1P, hCcard, hCspec⟩ := cyc6_color_at_most_two_pairs L₁ hL₁
  let shrinkTop (i : Fin 3) : Finset ℕ :=
    if h : (L₂ ⟨i.1, by omega⟩ ∩ C).Nonempty then
      (L₂ ⟨i.1, by omega⟩).erase h.choose
    else
      L₂ ⟨i.1, by omega⟩
  have hTopSub : ∀ i : Fin 3, shrinkTop i ⊆ L₂ ⟨i.1, by omega⟩ := by
    intro i; simp only [shrinkTop]; split_ifs
    · exact Finset.erase_subset _ _
    · exact Finset.Subset.rfl
  have hTopCard : ∀ i : Fin 3, 3 ≤ (shrinkTop i).card := by
    intro i; simp only [shrinkTop]; split_ifs with h
    · have := Finset.pred_card_le_card_erase (a := h.choose) (s := L₂ ⟨i.1, by omega⟩)
      have := hL₂ ⟨i.1, by omega⟩; omega
    · have := hL₂ ⟨i.1, by omega⟩; omega
  have hTopInter : ∀ i : Fin 3, (shrinkTop i ∩ C).card ≤ 1 := by
    intro i; simp only [shrinkTop]; split_ifs with h
    · have hmem : h.choose ∈ L₂ ⟨i.1, by omega⟩ ∩ C := h.choose_spec
      have hsub : (L₂ ⟨i.1, by omega⟩).erase h.choose ∩ C ⊆ C.erase h.choose := by
        intro x hx
        rw [Finset.mem_inter, Finset.mem_erase] at hx
        exact Finset.mem_erase.mpr ⟨hx.1.1, hx.2⟩
      have hC1 : (C.erase h.choose).card ≤ 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hmem).2]; omega
      exact (Finset.card_le_card hsub).trans hC1
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
  let shrinkBot (i : Fin 3) : Finset ℕ :=
    if h : (shrinkTop i ∩ C).Nonempty then
      (L₂ ⟨i.1 + 3, by omega⟩).erase h.choose
    else
      L₂ ⟨i.1 + 3, by omega⟩
  have hBotSub : ∀ i : Fin 3, shrinkBot i ⊆ L₂ ⟨i.1 + 3, by omega⟩ := by
    intro i; simp only [shrinkBot]; split_ifs
    · exact Finset.erase_subset _ _
    · exact Finset.Subset.rfl
  have hBotCard : ∀ i : Fin 3, 3 ≤ (shrinkBot i).card := by
    intro i; simp only [shrinkBot]; split_ifs with h
    · have := Finset.pred_card_le_card_erase (a := h.choose) (s := L₂ ⟨i.1 + 3, by omega⟩)
      have := hL₂ ⟨i.1 + 3, by omega⟩; omega
    · have := hL₂ ⟨i.1 + 3, by omega⟩; omega
  have hDisjPair : ∀ (i : Fin 3) (col : ℕ), col ∈ C →
      col ∈ shrinkTop i → col ∈ shrinkBot i → False := by
    intro i col hcolC hcolT hcolB
    have hne : (shrinkTop i ∩ C).Nonempty := ⟨col, Finset.mem_inter.mpr ⟨hcolT, hcolC⟩⟩
    have hcard1 : (shrinkTop i ∩ C).card = 1 := by
      have := hTopInter i
      have := Finset.card_pos.mpr hne
      omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard1
    have hch : hne.choose = col := by
      have h1 : hne.choose ∈ ({d} : Finset ℕ) := hd ▸ hne.choose_spec
      have h2 : col ∈ ({d} : Finset ℕ) := hd ▸ Finset.mem_inter.mpr ⟨hcolT, hcolC⟩
      simp only [Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    simp only [shrinkBot, hne, ↓reduceDIte, Finset.mem_erase] at hcolB
    exact hcolB.1 hch.symm
  let L₂' : Fin 6 → Finset ℕ := fun j =>
    if h : j.1 < 3 then shrinkTop ⟨j.1, h⟩ else shrinkBot ⟨j.1 - 3, by omega⟩
  have hL₂'sub : ∀ j, L₂' j ⊆ L₂ j := by
    intro j; simp only [L₂']; split_ifs with h
    · exact hTopSub ⟨j.1, h⟩
    · have heq : (⟨j.1 - 3 + 3, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
      simpa [heq] using hBotSub ⟨j.1 - 3, by omega⟩
  have hL₂'card : ∀ j, 3 ≤ (L₂' j).card := by
    intro j; simp only [L₂']; split_ifs with h
    · exact hTopCard ⟨j.1, h⟩
    · exact hBotCard ⟨j.1 - 3, by omega⟩
  obtain ⟨c₂, hc2L', hc2P⟩ := cyc6_three_choosable L₂' hL₂'card
  refine ⟨c₁, c₂, hc1L, hc1P, fun j => hL₂'sub j (hc2L' j), hc2P, ?_⟩
  intro col
  by_cases hcolC : col ∈ C
  · have h1 : (Finset.univ.filter fun i : Fin 6 => c₁ i = col).card ≤ 2 :=
      cyc6_color_count_le_two hc1P col
    have h2 : (Finset.univ.filter fun i : Fin 6 => c₂ i = col).card ≤ 1 := by
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun i : Fin 6 => c₂ i = col).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hmod : a.1 % 3 = b.1 % 3 := by
        by_contra hne
        exact hc2P a b ⟨hab, hne⟩ (ha.trans hb.symm)
      have ha' := ha ▸ hc2L' a
      have hb' := hb ▸ hc2L' b
      fin_cases a <;> fin_cases b <;> simp at hab hmod
      · exact hDisjPair 0 col hcolC (by simpa [L₂'] using ha') (by simpa [L₂'] using hb')
      · exact hDisjPair 1 col hcolC (by simpa [L₂'] using ha') (by simpa [L₂'] using hb')
      · exact hDisjPair 2 col hcolC (by simpa [L₂'] using ha') (by simpa [L₂'] using hb')
      · exact hDisjPair 0 col hcolC (by simpa [L₂'] using hb') (by simpa [L₂'] using ha')
      · exact hDisjPair 1 col hcolC (by simpa [L₂'] using hb') (by simpa [L₂'] using ha')
      · exact hDisjPair 2 col hcolC (by simpa [L₂'] using hb') (by simpa [L₂'] using ha')
    omega
  · have h1 := hCspec col hcolC
    have h2 := cyc6_color_count_le_two hc2P col
    omega

/-! ### Section 3: Disjoint unions of path squares and cycle squares -/

private def PathSq (q : ℕ) : SimpleGraph (Fin q) where
  Adj a b := a ≠ b ∧ a.1 ≤ b.1 + 2 ∧ b.1 ≤ a.1 + 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def CycSq (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a.1 + n - b.1) % n ≤ 2 ∨ (b.1 + n - a.1) % n ≤ 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma cycSq6_eq_cyc6 (a b : Fin 6) : (CycSq 6).Adj a b ↔ Cyc6.Adj a b := by
  simp only [CycSq, Cyc6]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    have ha := a.isLt; have hb := b.isLt
    have hne' : a.1 ≠ b.1 := fun heq => hne (Fin.ext heq)
    omega
  · rintro ⟨hne, hmod⟩
    refine ⟨hne, ?_⟩
    have ha := a.isLt; have hb := b.isLt
    omega

private abbrev SUVert (q : ℕ) (cs : List ℕ) : Type :=
  Fin q ⊕ (i : Fin cs.length) × Fin (cs[i])

private def SUGraph (q : ℕ) (cs : List ℕ) : SimpleGraph (SUVert q cs) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => (PathSq q).Adj a b
    | Sum.inr ⟨i, a⟩, Sum.inr ⟨j, b⟩ => ∃ h : i = j, (CycSq cs[j]).Adj (h ▸ a) b
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact h.symm
      | inr _ => exact False.elim h
    | inr p₁ =>
      cases y with
      | inl _ => exact False.elim h
      | inr p₂ =>
        rcases p₁ with ⟨i, a⟩; rcases p₂ with ⟨j, b⟩
        obtain ⟨rfl, hadj⟩ := h
        exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl a => exact h.ne rfl
    | inr p =>
      rcases p with ⟨i, a⟩
      obtain ⟨_, hadj⟩ := h
      exact hadj.ne rfl⟩

private lemma sum_fin_list_get (cs : List ℕ) :
    (∑ i : Fin cs.length, cs[i]) = cs.sum := by
  induction cs with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    change (∑ i : Fin (l.length + 1), (a :: l)[i]) = a + l.sum
    rw [Fin.sum_univ_succ]
    exact congrArg (a + ·) ih

private lemma card_suVert (q : ℕ) (cs : List ℕ) :
    Fintype.card (SUVert q cs) = q + cs.sum := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  congr 1
  exact sum_fin_list_get cs

private lemma list_perm_equiv {cs₁ cs₂ : List ℕ} (hperm : cs₁.Perm cs₂) :
    ∃ σ : Fin cs₁.length ≃ Fin cs₂.length, ∀ i, cs₁[i] = cs₂[σ i] := by
  induction hperm with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ hp ih =>
    obtain ⟨σ, hσ⟩ := ih
    let τ : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun := fun i =>
          if h : i.1 = 0 then ⟨0, by simp⟩
          else ⟨(σ ⟨i.1 - 1, by have := i.isLt; simp at this; omega⟩).1 + 1,
            Nat.succ_lt_succ (σ _).isLt⟩
        invFun := fun j =>
          if h : j.1 = 0 then ⟨0, by simp⟩
          else ⟨(σ.symm ⟨j.1 - 1, by have := j.isLt; simp at this; omega⟩).1 + 1,
            Nat.succ_lt_succ (σ.symm _).isLt⟩
        left_inv := fun i => by
          by_cases h : i.1 = 0
          · ext; simp [h]
          · ext
            simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]
            dsimp; omega
        right_inv := fun j => by
          by_cases h : j.1 = 0
          · ext; simp [h]
          · ext
            simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]
            dsimp; omega }
    refine ⟨τ, fun i => ?_⟩
    by_cases h : i.1 = 0
    · have hi : i = ⟨0, by simp⟩ := Fin.ext h
      subst hi
      simp [τ]
    · cases i with | mk v hv =>
        cases v with
        | zero => exact absurd rfl h
        | succ k =>
          have hk : k < l₁.length := by simp only [List.length_cons] at hv; omega
          have hτ : τ ⟨k + 1, hv⟩ = ⟨(σ ⟨k, hk⟩).1 + 1, Nat.succ_lt_succ (σ _).isLt⟩ := by
            dsimp only [τ, Equiv.coe_fn_mk]
            rw [dif_neg (Nat.succ_ne_zero k)]
            rfl
          show l₁[k]'hk = (x :: l₂)[τ ⟨k + 1, hv⟩]
          rw [congrArg (fun idx : Fin (x :: l₂).length => (x :: l₂)[idx]) hτ]
          exact hσ ⟨k, hk⟩
  | swap x y l =>
    let τ : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      { toFun := fun i =>
          if h0 : i.1 = 0 then ⟨1, by simp⟩
          else if h1 : i.1 = 1 then ⟨0, by simp⟩
          else ⟨i.1, by simpa using i.isLt⟩
        invFun := fun i =>
          if h0 : i.1 = 0 then ⟨1, by simp⟩
          else if h1 : i.1 = 1 then ⟨0, by simp⟩
          else ⟨i.1, by simpa using i.isLt⟩
        left_inv := fun i => by
          by_cases h0 : i.1 = 0
          · ext; simp [h0]
          · by_cases h1 : i.1 = 1
            · ext; simp [h1]
            · ext; simp [h0, h1]
        right_inv := fun i => by
          by_cases h0 : i.1 = 0
          · ext; simp [h0]
          · by_cases h1 : i.1 = 1
            · ext; simp [h1]
            · ext; simp [h0, h1] }
    refine ⟨τ, fun i => ?_⟩
    cases i with | mk v hv =>
      match v with
      | 0 => simp [τ]
      | 1 => simp [τ]
      | k + 2 => simp [τ]
  | trans _ _ ih1 ih2 =>
    obtain ⟨σ1, h1⟩ := ih1
    obtain ⟨σ2, h2⟩ := ih2
    exact ⟨σ1.trans σ2, fun i => (h1 i).trans (h2 (σ1 i))⟩

private lemma eq4_su_perm {q : ℕ} {cs₁ cs₂ : List ℕ} (hperm : cs₁.Perm cs₂)
    (h2 : Eq4Choosable (SUGraph q cs₂)) : Eq4Choosable (SUGraph q cs₁) := by
  classical
  obtain ⟨σ, hσ⟩ := list_perm_equiv hperm
  let φ : SUVert q cs₁ ≃ SUVert q cs₂ :=
    Equiv.sumCongr (Equiv.refl (Fin q))
      { toFun := fun ⟨i, a⟩ => ⟨σ i, Fin.cast (hσ i) a⟩
        invFun := fun ⟨j, b⟩ => ⟨σ.symm j, Fin.cast (by simpa using (hσ (σ.symm j)).symm) b⟩
        left_inv := fun ⟨i, a⟩ => by
          refine Sigma.ext (σ.symm_apply_apply i) ?_
          rw [Fin.heq_ext_iff (by simp [σ.symm_apply_apply i])]
          simp
        right_inv := fun ⟨j, b⟩ => by
          refine Sigma.ext (σ.apply_symm_apply j) ?_
          rw [Fin.heq_ext_iff (by simp [σ.apply_symm_apply j])]
          simp }
  refine eq4_of_hom_equiv φ ?_ h2
  intro x y hxy
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hxy
    | inr p => exact False.elim hxy
  | inr p =>
    cases y with
    | inl b => exact False.elim hxy
    | inr p' =>
      rcases p with ⟨i, a⟩
      rcases p' with ⟨j, b⟩
      obtain ⟨rfl, hadj⟩ := hxy
      refine ⟨rfl, ?_⟩
      simpa [CycSq, φ, hσ i] using hadj

private lemma cycSq_step_hom {n : ℕ} (hn : 8 ≤ n) (a b : Fin n)
    (ha : 8 ≤ a.1) (hb : 8 ≤ b.1) (hadj : (CycSq n).Adj a b) :
    a.1 - 8 ≠ b.1 - 8 ∧ a.1 - 8 ≤ (b.1 - 8) + 2 ∧ b.1 - 8 ≤ (a.1 - 8) + 2 := by
  rcases hadj with ⟨hne, h⟩
  have hne' : a.1 ≠ b.1 := fun heq => hne (Fin.ext heq)
  have ha' := a.isLt; have hb' := b.isLt
  refine ⟨by omega, ?_, ?_⟩ <;> rcases h with h1 | h2
  · by_cases hab : b.1 ≤ a.1
    · have : (a.1 + n - b.1) % n = a.1 - b.1 := by
        have heq : a.1 + n - b.1 = (a.1 - b.1) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (a.1 + n - b.1) % n = a.1 + n - b.1 := Nat.mod_eq_of_lt (by omega)
      omega
  · by_cases hba : a.1 ≤ b.1
    · have : (b.1 + n - a.1) % n = b.1 - a.1 := by
        have heq : b.1 + n - a.1 = (b.1 - a.1) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (b.1 + n - a.1) % n = b.1 + n - a.1 := Nat.mod_eq_of_lt (by omega)
      omega
  · by_cases hab : b.1 ≤ a.1
    · have : (a.1 + n - b.1) % n = a.1 - b.1 := by
        have heq : a.1 + n - b.1 = (a.1 - b.1) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (a.1 + n - b.1) % n = a.1 + n - b.1 := Nat.mod_eq_of_lt (by omega)
      omega
  · by_cases hba : a.1 ≤ b.1
    · have : (b.1 + n - a.1) % n = b.1 - a.1 := by
        have heq : b.1 + n - a.1 = (b.1 - a.1) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (b.1 + n - a.1) % n = b.1 + n - a.1 := Nat.mod_eq_of_lt (by omega)
      omega

private lemma cycSq_neighbors_bound {n : ℕ} (hn : 8 ≤ n) (a b : Fin n)
    (hadj : (CycSq n).Adj a b) :
    (a.1 = 7 → b.1 < 8 ∨ b.1 = 8 ∨ b.1 = 9) ∧
    (a.1 = 6 → b.1 < 8 ∨ b.1 = 8) ∧
    (a.1 = 5 → b.1 < 8) ∧
    (a.1 = 4 → b.1 < 8) ∧
    (a.1 = 3 → b.1 < 4 ∨ b.1 = 4 ∨ b.1 = 5) ∧
    (a.1 = 2 → b.1 < 4 ∨ b.1 = 4) ∧
    (a.1 = 1 → b.1 < 4 ∨ b.1 = n - 1) ∧
    (a.1 = 0 → b.1 < 4 ∨ b.1 = n - 1 ∨ b.1 = n - 2) := by
  rcases hadj with ⟨hne, h⟩
  have hb := b.isLt
  have h1 : ∀ d : ℕ, d < n → (d + n - b.1) % n ≤ 2 →
      (b.1 ≤ d ∧ d - b.1 ≤ 2) ∨ (d < b.1 ∧ d + n - b.1 ≤ 2) := by
    intro d hd hmod
    by_cases hbd : b.1 ≤ d
    · left
      have heq : d + n - b.1 = (d - b.1) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
      exact ⟨hbd, hmod⟩
    · right
      rw [Nat.mod_eq_of_lt (by omega)] at hmod
      exact ⟨by omega, hmod⟩
  have h2 : ∀ d : ℕ, d < n → (b.1 + n - d) % n ≤ 2 →
      (d ≤ b.1 ∧ b.1 - d ≤ 2) ∨ (b.1 < d ∧ b.1 + n - d ≤ 2) := by
    intro d hd hmod
    by_cases hdb : d ≤ b.1
    · left
      have heq : b.1 + n - d = (b.1 - d) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
      exact ⟨hdb, hmod⟩
    · right
      rw [Nat.mod_eq_of_lt (by omega)] at hmod
      exact ⟨by omega, hmod⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro ha
  · rcases h with h' | h'
    · have := h1 7 (by omega) (ha ▸ h'); omega
    · have := h2 7 (by omega) (ha ▸ h'); omega
  · rcases h with h' | h'
    · have := h1 6 (by omega) (ha ▸ h'); omega
    · have := h2 6 (by omega) (ha ▸ h'); omega
  · rcases h with h' | h'
    · have := h1 5 (by omega) (ha ▸ h'); omega
    · have := h2 5 (by omega) (ha ▸ h'); omega
  · rcases h with h' | h'
    · have := h1 4 (by omega) (ha ▸ h'); omega
    · have := h2 4 (by omega) (ha ▸ h'); omega
  · rcases h with h' | h'
    · have := h1 3 (by omega) (ha ▸ h'); omega
    · have := h2 3 (by omega) (ha ▸ h'); omega
  · rcases h with h' | h'
    · have := h1 2 (by omega) (ha ▸ h'); omega
    · have := h2 2 (by omega) (ha ▸ h'); omega
  · rcases h with h' | h'
    · have := h1 1 (by omega) (ha ▸ h'); omega
    · have := h2 1 (by omega) (ha ▸ h'); omega
  · rcases h with h' | h'
    · have := h1 0 (by omega) (ha ▸ h'); omega
    · have := h2 0 (by omega) (ha ▸ h'); omega

private lemma eq4_su_peel_path4 {q : ℕ} {cs : List ℕ} (hq4 : 4 ≤ q)
    (hIH : Eq4Choosable (SUGraph (q - 4) cs)) : Eq4Choosable (SUGraph q cs) := by
      classical
      intro L hL
      let S : Finset (SUVert q cs) :=
        Finset.univ.filter fun w =>
          match w with
          | Sum.inl a => a.1 < 4
          | Sum.inr _ => False
      have hScard : S.card = 4 * 1 := by
        have hbij : S.card = (Finset.univ : Finset (Fin 4)).card := by
          refine Finset.card_bij (fun w hw =>
            match w, hw with
            | Sum.inl a, hw => ⟨a.1, by simpa [S] using hw⟩
            | Sum.inr _, hw => False.elim (by simp [S] at hw)) ?_ ?_ ?_
          · intro w hw; exact Finset.mem_univ _
          · intro w₁ hw₁ w₂ hw₂ heq
            cases w₁ with
            | inl a₁ =>
              cases w₂ with
              | inl a₂ =>
                dsimp at heq
                exact congrArg Sum.inl (Fin.ext (congrArg (fun x : Fin 4 => x.1) heq))
              | inr _ => exact False.elim (by simp [S] at hw₂)
            | inr _ => exact False.elim (by simp [S] at hw₁)
          · intro i _
            exact ⟨Sum.inl ⟨i.1, by omega⟩, by simp [S], by ext; rfl⟩
        simpa using hbij
      let φ : {w : SUVert q cs // w ∉ S} ≃ SUVert (q - 4) cs :=
        { toFun := fun ⟨w, hw⟩ =>
            match w, hw with
            | Sum.inl a, hw => Sum.inl ⟨a.1 - 4, by simp [S] at hw; omega⟩
            | Sum.inr p, _ => Sum.inr p
          invFun := fun u =>
            match u with
            | Sum.inl a => ⟨Sum.inl ⟨a.1 + 4, by omega⟩, by simp [S]⟩
            | Sum.inr p => ⟨Sum.inr p, by simp [S]⟩
          left_inv := fun ⟨w, hw⟩ => by
            cases w with
            | inl a =>
              simp [S] at hw
              apply Subtype.ext; apply congrArg Sum.inl; apply Fin.ext; dsimp; omega
            | inr p => rfl
          right_inv := fun u => by
            cases u with
            | inl a => apply congrArg Sum.inl; apply Fin.ext; dsimp; omega
            | inr p => rfl }
      have hhom : ∀ x y : {w : SUVert q cs // w ∉ S},
          ((SUGraph q cs).induce {w | w ∉ S}).Adj x y →
          (SUGraph (q - 4) cs).Adj (φ x) (φ y) := by
        intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        cases x with
        | inl a =>
          cases y with
          | inl b =>
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx hy
            simp only [SimpleGraph.induce_adj, SUGraph, PathSq, φ] at hxy ⊢
            have h1 := hxy.2.1; have h2 := hxy.2.2
            refine ⟨?_, by dsimp; omega, by dsimp; omega⟩
            intro heq; apply hxy.1; apply Fin.ext; have := congrArg (fun z : Fin (q - 4) => z.1) heq; dsimp at this; omega
          | inr _ => exact False.elim hxy
        | inr p₁ =>
          cases y with
          | inl _ => exact False.elim hxy
          | inr p₂ => exact hxy
      obtain ⟨c₀, hc₀⟩ := eq4_of_hom_equiv φ hhom hIH (fun u => L u.1) (fun u => hL u.1)
      let v4 (k : Fin 4) : SUVert q cs := Sum.inl ⟨k.1, by omega⟩
      let bad (k : Fin 4) : Finset ℕ :=
        (Finset.univ.filter fun u : {w : SUVert q cs // w ∉ S} =>
          (SUGraph q cs).Adj (v4 k) u.1).image c₀
      let A (k : Fin 4) : Finset ℕ := L (v4 k) \ bad k
      have hbad0 : (bad 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
        intro ⟨u, hu⟩ _ hadj
        cases u with
        | inl b => simp [S] at hu; simp [SUGraph, PathSq, v4] at hadj; omega
        | inr _ => simp [SUGraph, v4] at hadj
      have hbad1 : (bad 1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
        intro ⟨u, hu⟩ _ hadj
        cases u with
        | inl b => simp [S] at hu; simp [SUGraph, PathSq, v4] at hadj; omega
        | inr _ => simp [SUGraph, v4] at hadj
      have hbad2 : (bad 2).card ≤ 1 := by
        have hsub : (Finset.univ.filter fun u : {w : SUVert q cs // w ∉ S} =>
            (SUGraph q cs).Adj (v4 2) u.1) ⊆
            if h : 4 < q then {⟨Sum.inl ⟨4, h⟩, by simp [S]⟩} else ∅ := by
          intro ⟨u, hu⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          cases u with
          | inl b =>
            simp [S] at hu
            simp [SUGraph, PathSq, v4] at hmem
            have hb4 : b.1 = 4 := by omega
            have hq4' : 4 < q := by omega
            simp only [hq4', ↓reduceDIte, Finset.mem_singleton]
            apply Subtype.ext; apply congrArg Sum.inl; exact Fin.ext hb4
          | inr _ => simp [SUGraph, v4] at hmem
        refine Finset.card_image_le.trans ((Finset.card_le_card hsub).trans ?_)
        split_ifs <;> simp
      have hbad3 : (bad 3).card ≤ 2 := by
        let T : Finset {w : SUVert q cs // w ∉ S} :=
          (if h : 4 < q then {⟨Sum.inl ⟨4, h⟩, by simp [S]⟩} else ∅) ∪
          (if h : 5 < q then {⟨Sum.inl ⟨5, h⟩, by simp [S]⟩} else ∅)
        have hsub : (Finset.univ.filter fun u : {w : SUVert q cs // w ∉ S} =>
            (SUGraph q cs).Adj (v4 3) u.1) ⊆ T := by
          intro ⟨u, hu⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          cases u with
          | inl b =>
            simp [S] at hu
            simp [SUGraph, PathSq, v4] at hmem
            have hb45 : b.1 = 4 ∨ b.1 = 5 := by omega
            rcases hb45 with hb4 | hb5
            · apply Finset.mem_union_left
              have h4 : 4 < q := by omega
              simp only [h4, ↓reduceDIte, Finset.mem_singleton]
              apply Subtype.ext; apply congrArg Sum.inl; exact Fin.ext hb4
            · apply Finset.mem_union_right
              have h5 : 5 < q := by omega
              simp only [h5, ↓reduceDIte, Finset.mem_singleton]
              apply Subtype.ext; apply congrArg Sum.inl; exact Fin.ext hb5
          | inr _ => simp [SUGraph, v4] at hmem
        have hTcard : T.card ≤ 2 := by
          refine (Finset.card_union_le _ _).trans ?_
          have h1 : (if h : 4 < q then ({⟨Sum.inl ⟨4, h⟩, by simp [S]⟩} : Finset {w : SUVert q cs // w ∉ S}) else ∅).card ≤ 1 := by
            split_ifs <;> simp
          have h2 : (if h : 5 < q then ({⟨Sum.inl ⟨5, h⟩, by simp [S]⟩} : Finset {w : SUVert q cs // w ∉ S}) else ∅).card ≤ 1 := by
            split_ifs <;> simp
          omega
        exact Finset.card_image_le.trans ((Finset.card_le_card hsub).trans hTcard)
      have hA_card : ∀ k : Fin 4, (L (v4 k)).card - (bad k).card ≤ (A k).card :=
        fun k => Finset.le_card_sdiff (bad k) (L (v4 k))
      obtain ⟨c3, c2, c1, c0, hc3, hc2, hc1, hc0, h32, h31, h30, h21, h20, h10⟩ :=
        lem_distinct4_pelsmajer (A 3) (A 2) (A 1) (A 0)
          (by have ha := hA_card 3; have hl := hL (v4 3); omega)
          (by have ha := hA_card 2; have hl := hL (v4 2); omega)
          (by have ha := hA_card 1; have hl := hL (v4 1); omega)
          (by have ha := hA_card 0; have hl := hL (v4 0); omega)
          (Or.inl (by have ha := hA_card 0; have hl := hL (v4 0); omega))
      let cols : Fin 4 → ℕ := ![c0, c1, c2, c3]
      have hcols_inj : Function.Injective cols := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [cols] at hij ⊢ <;>
          first | exact False.elim (h10.symm hij) | exact False.elim (h20.symm hij)
                | exact False.elim (h30.symm hij) | exact False.elim (h10 hij)
                | exact False.elim (h21.symm hij) | exact False.elim (h31.symm hij)
                | exact False.elim (h20 hij) | exact False.elim (h21 hij)
                | exact False.elim (h32.symm hij) | exact False.elim (h30 hij)
                | exact False.elim (h31 hij) | exact False.elim (h32 hij)
      have hcols_mem : ∀ k : Fin 4, cols k ∈ A k := by
        intro k; fin_cases k <;> simp [cols, hc0, hc1, hc2, hc3]
      let toIdx : {w : SUVert q cs // w ∈ S} → Fin 4 := fun ⟨w, hw⟩ =>
        match w, hw with
        | Sum.inl a, hw => ⟨a.1, by simpa [S] using hw⟩
        | Sum.inr _, hw => False.elim (by simp [S] at hw)
      have htoIdx_inj : Function.Injective toIdx := by
        intro ⟨x, hx⟩ ⟨y, hy⟩ heq
        cases x with
        | inl a₁ =>
          cases y with
          | inl a₂ =>
            dsimp [toIdx] at heq
            apply Subtype.ext; apply congrArg Sum.inl
            exact Fin.ext (congrArg (fun z : Fin 4 => z.1) heq)
          | inr _ => exact False.elim (by simp [S] at hy)
        | inr _ => exact False.elim (by simp [S] at hx)
      let c₁ : {w : SUVert q cs // w ∈ S} → ℕ := fun x => cols (toIdx x)
      have hc1_inj : Function.Injective c₁ := hcols_inj.comp htoIdx_inj
      refine eq4_gpelsmajer (SUGraph q cs) L S 1 hScard c₀ hc₀ c₁ ?_ ?_ ?_ ?_
      · intro ⟨w, hw⟩
        cases w with
        | inl a =>
          have ha4 : a.1 < 4 := by simpa [S] using hw
          have hmem := (Finset.mem_sdiff.mp (hcols_mem ⟨a.1, ha4⟩)).1
          have hfeq : (⟨a.1, by omega⟩ : Fin q) = a := Fin.ext rfl
          simpa [c₁, toIdx, v4, hfeq] using hmem
        | inr _ => exact False.elim (by simp [S] at hw)
      · intro ⟨w, hw⟩ u hadj heq
        cases w with
        | inl a =>
          have ha4 : a.1 < 4 := by simpa [S] using hw
          have hnot := (Finset.mem_sdiff.mp (hcols_mem ⟨a.1, ha4⟩)).2
          apply hnot
          refine Finset.mem_image.mpr ⟨u, ?_, heq.symm⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hfeq : (⟨a.1, by omega⟩ : Fin q) = a := Fin.ext rfl
          simpa [v4, hfeq] using hadj
        | inr _ => exact False.elim (by simp [S] at hw)
      · intro x y hadj heq
        exact hadj.ne (congrArg Subtype.val (hc1_inj heq))
      · intro col
        by_cases hne : ∃ x : {w : SUVert q cs // w ∈ S}, c₁ x = col
        · obtain ⟨x, hx⟩ := hne
          have hsub : (Finset.univ.filter fun y : {w : SUVert q cs // w ∈ S} => c₁ y = col) ⊆ {x} := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hy ⊢
            exact hc1_inj (hy.trans hx.symm)
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hemp : (Finset.univ.filter fun y : {w : SUVert q cs // w ∈ S} => c₁ y = col) = ∅ := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hy; exact hne ⟨y, hy⟩
          rw [hemp]; simp

open Classical in
private noncomputable def cyc8Set (q n : ℕ) (cs' : List ℕ) : Finset (SUVert q (n :: cs')) :=
  Finset.univ.filter fun w =>
    match w with
    | Sum.inl _ => False
    | Sum.inr ⟨i, a⟩ => i = ⟨0, Nat.zero_lt_succ _⟩ ∧ a.1 < 8

private lemma mem_cyc8Set_inl {q n : ℕ} {cs' : List ℕ} (a : Fin q) :
    (Sum.inl a : SUVert q (n :: cs')) ∉ cyc8Set q n cs' := by
  simp only [cyc8Set, Finset.mem_filter, Finset.mem_univ, true_and, not_false_eq_true]

private lemma mem_cyc8Set_inr {q n : ℕ} {cs' : List ℕ} (i : Fin (n :: cs').length)
    (a : Fin (n :: cs')[i]) :
    (Sum.inr ⟨i, a⟩ : SUVert q (n :: cs')) ∈ cyc8Set q n cs' ↔
      i = ⟨0, Nat.zero_lt_succ _⟩ ∧ a.1 < 8 := by
  simp only [cyc8Set, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma cyc8Set_card {q n : ℕ} {cs' : List ℕ} (hn8 : 8 ≤ n) :
    (cyc8Set q n cs').card = 4 * 2 := by
  let idx0 : Fin (n :: cs').length := ⟨0, Nat.zero_lt_succ _⟩
  have hbij : (cyc8Set q n cs').card = (Finset.univ : Finset (Fin 8)).card := by
    refine Finset.card_bij (fun w hw =>
      match w, hw with
      | Sum.inl a, hw => False.elim (mem_cyc8Set_inl a hw)
      | Sum.inr ⟨i, a⟩, hw => ⟨a.1, ((mem_cyc8Set_inr i a).mp hw).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w₁ hw₁ w₂ hw₂ heq
      cases w₁ with
      | inl a => exact False.elim (mem_cyc8Set_inl a hw₁)
      | inr p₁ =>
        cases w₂ with
        | inl a => exact False.elim (mem_cyc8Set_inl a hw₂)
        | inr p₂ =>
          rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
          have h1 := (mem_cyc8Set_inr i₁ a₁).mp hw₁
          have h2 := (mem_cyc8Set_inr i₂ a₂).mp hw₂
          rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun z : Fin 8 => z.1) heq))))
    · intro k _
      exact ⟨Sum.inr ⟨idx0, ⟨k.1, by change k.1 < n; omega⟩⟩,
        (mem_cyc8Set_inr idx0 _).mpr ⟨rfl, k.isLt⟩,
        by ext; rfl⟩
  simpa using hbij

private noncomputable def cyc8Equiv {q n : ℕ} {cs' : List ℕ} (hn8 : 8 ≤ n) :
    {w : SUVert q (n :: cs') // w ∉ cyc8Set q n cs'} ≃ SUVert (q + (n - 8)) cs' :=
  let idx0 : Fin (n :: cs').length := ⟨0, Nat.zero_lt_succ _⟩
  { toFun := fun ⟨w, hw⟩ =>
      match w, hw with
      | Sum.inl a, _ => Sum.inl ⟨a.1, by omega⟩
      | Sum.inr ⟨i, a⟩, hw =>
        if hi : i.1 = 0 then
          Sum.inl ⟨q + (a.1 - 8), by
            have hi0 : i = idx0 := Fin.ext hi
            have ha8 : 8 ≤ a.1 := by
              by_contra hlt; exact hw ((mem_cyc8Set_inr i a).mpr ⟨hi0, by omega⟩)
            have han : a.1 < n := by subst hi0; exact a.isLt
            omega⟩
        else
          Sum.inr ⟨⟨i.1 - 1, by have hilt := i.isLt; simp only [List.length_cons] at hilt; omega⟩,
            Fin.cast (by
              cases i with | mk v hv =>
                cases v with
                | zero => exact absurd rfl hi
                | succ k => rfl) a⟩
    invFun := fun u =>
      match u with
      | Sum.inl a =>
        if ha : a.1 < q then
          ⟨Sum.inl ⟨a.1, ha⟩, mem_cyc8Set_inl _⟩
        else
          ⟨Sum.inr ⟨idx0, ⟨a.1 - q + 8, by have ha_lt := a.isLt; change a.1 - q + 8 < n; omega⟩⟩,
            fun h => by have := ((mem_cyc8Set_inr _ _).mp h).2; dsimp at this; omega⟩
      | Sum.inr ⟨j, b⟩ =>
        ⟨Sum.inr ⟨⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩, b⟩,
          fun h => absurd (congrArg Fin.val ((mem_cyc8Set_inr _ _).mp h).1) (Nat.succ_ne_zero _)⟩
    left_inv := fun ⟨w, hw⟩ => by
      cases w with
      | inl a =>
        apply Subtype.ext; dsimp only; rw [dif_pos a.isLt]
      | inr p =>
        rcases p with ⟨i, a⟩
        by_cases hi : i.1 = 0
        · have hi0 : i = idx0 := Fin.ext hi
          subst hi0
          have ha8 : 8 ≤ a.1 := by
            by_contra hlt; exact hw ((mem_cyc8Set_inr idx0 a).mpr ⟨rfl, by omega⟩)
          apply Subtype.ext
          dsimp only; rw [dif_pos (rfl : idx0.1 = 0)]
          have hnq : ¬ q + (a.1 - 8) < q := by omega
          dsimp only; rw [dif_neg hnq]
          apply congrArg Sum.inr
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
        · apply Subtype.ext
          dsimp only; rw [dif_neg hi]
          apply congrArg Sum.inr
          cases i with | mk v hv =>
            cases v with
            | zero => exact absurd rfl hi
            | succ k => exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))
    right_inv := fun u => by
      cases u with
      | inl a =>
        by_cases ha : a.1 < q
        · dsimp only; rw [dif_pos ha]
        · dsimp only; rw [dif_neg ha]
          dsimp only; rw [dif_pos (rfl : idx0.1 = 0)]
          apply congrArg Sum.inl; apply Fin.ext; dsimp; omega
      | inr p =>
        rcases p with ⟨j, b⟩
        dsimp only; rw [dif_neg (Nat.succ_ne_zero j.1)]
        apply congrArg Sum.inr
        exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl)) }

private lemma cyc8Equiv_hom {q n : ℕ} {cs' : List ℕ} (hn8 : 8 ≤ n) :
    ∀ x y : {w : SUVert q (n :: cs') // w ∉ cyc8Set q n cs'},
      ((SUGraph q (n :: cs')).induce {w | w ∉ cyc8Set q n cs'}).Adj x y →
      (SUGraph (q + (n - 8)) cs').Adj (cyc8Equiv hn8 x) (cyc8Equiv hn8 y) := by
  let idx0 : Fin (n :: cs').length := ⟨0, Nat.zero_lt_succ _⟩
  intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp only [SimpleGraph.induce_adj, SUGraph, PathSq, cyc8Equiv, Equiv.coe_fn_mk] at hxy ⊢
      exact ⟨fun h => hxy.1 (Fin.ext (congrArg (fun z : Fin (q + (n - 8)) => z.1) h)), hxy.2.1, hxy.2.2⟩
    | inr _ => exact False.elim hxy
  | inr p₁ =>
    cases y with
    | inl _ => exact False.elim hxy
    | inr p₂ =>
      rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
      obtain ⟨rfl, hadj⟩ := hxy
      by_cases hi : i₁.1 = 0
      · have hi0 : i₁ = idx0 := Fin.ext hi
        subst hi0
        have ha1 : 8 ≤ a₁.1 := by
          by_contra hlt; exact hx ((mem_cyc8Set_inr idx0 a₁).mpr ⟨rfl, by omega⟩)
        have ha2 : 8 ≤ a₂.1 := by
          by_contra hlt; exact hy ((mem_cyc8Set_inr idx0 a₂).mpr ⟨rfl, by omega⟩)
        have hst := cycSq_step_hom hn8 a₁ a₂ ha1 ha2 hadj
        have h1 := hst.2.1; have h2 := hst.2.2
        dsimp only [cyc8Equiv, Equiv.coe_fn_mk]
        rw [dif_pos (rfl : idx0.1 = 0)]
        dsimp only [SUGraph, PathSq]
        refine ⟨?_, by dsimp; omega, by dsimp; omega⟩
        intro h; apply hst.1
        have := congrArg (fun z : Fin (q + (n - 8)) => z.1) h; dsimp at this; omega
      · cases i₁ with | mk v hv =>
          cases v with
          | zero => exact absurd rfl hi
          | succ k =>
            dsimp only [cyc8Equiv, Equiv.coe_fn_mk]
            rw [dif_neg (Nat.succ_ne_zero k)]
            exact ⟨rfl, hadj⟩

private lemma eq4_su_peel_cyc8 {q n : ℕ} {cs' : List ℕ} (hn8 : 8 ≤ n)
    (hIH : Eq4Choosable (SUGraph (q + (n - 8)) cs')) :
    Eq4Choosable (SUGraph q (n :: cs')) := by
        classical
        intro L hL
        let cs1 := n :: cs'
        let idx0 : Fin cs1.length := ⟨0, Nat.zero_lt_succ _⟩
        let S : Finset (SUVert q cs1) := cyc8Set q n cs'
        have hScard : S.card = 4 * 2 := cyc8Set_card hn8
        obtain ⟨c₀, hc₀⟩ := eq4_of_hom_equiv (cyc8Equiv hn8) (cyc8Equiv_hom hn8) hIH (fun u => L u.1) (fun u => hL u.1)
        -- Helper to construct vertices `v_k` (`k < 8`) in cycle 0
        let v (k : Fin 8) : SUVert q cs1 := Sum.inr ⟨idx0, ⟨k.1, by change k.1 < n; omega⟩⟩
        let badOut (k : Fin 8) : Finset ℕ :=
          (Finset.univ.filter fun u : {w : SUVert q cs1 // w ∉ S} =>
            (SUGraph q cs1).Adj (v k) u.1).image c₀
        -- Bounds on external neighbors of `v 7, v 6`
        have hbad7 : (badOut 7).card ≤ 2 := by
          let T : Finset {w : SUVert q cs1 // w ∉ S} :=
            (if h : 8 < n then {⟨Sum.inr ⟨idx0, ⟨8, h⟩⟩, fun hm => by have := ((mem_cyc8Set_inr _ _).mp hm).2; dsimp at this; omega⟩} else ∅) ∪
            (if h : 9 < n then {⟨Sum.inr ⟨idx0, ⟨9, h⟩⟩, fun hm => by have := ((mem_cyc8Set_inr _ _).mp hm).2; dsimp at this; omega⟩} else ∅)
          have hsub : (Finset.univ.filter fun u : {w : SUVert q cs1 // w ∉ S} =>
              (SUGraph q cs1).Adj (v 7) u.1) ⊆ T := by
            intro ⟨u, hu⟩ hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            cases u with
            | inl _ => simp only [SUGraph, v] at hmem
            | inr p =>
              rcases p with ⟨j, b⟩
              obtain ⟨rfl, hadj⟩ := hmem
              have hb8 : 8 ≤ b.1 := by
                by_contra hlt; exact hu ((mem_cyc8Set_inr idx0 b).mpr ⟨rfl, by omega⟩)
              have hnb := (cycSq_neighbors_bound hn8 ⟨7, by omega⟩ b hadj).1 rfl
              rcases hnb with hlt | h8 | h9
              · omega
              · apply Finset.mem_union_left
                have hn8' : 8 < n := by have := b.isLt; change b.1 < n at this; omega
                simp only [hn8', ↓reduceDIte, Finset.mem_singleton]
                apply Subtype.ext; apply congrArg Sum.inr
                exact Sigma.ext rfl (heq_of_eq (Fin.ext h8))
              · apply Finset.mem_union_right
                have hn9' : 9 < n := by have := b.isLt; change b.1 < n at this; omega
                simp only [hn9', ↓reduceDIte, Finset.mem_singleton]
                apply Subtype.ext; apply congrArg Sum.inr
                exact Sigma.ext rfl (heq_of_eq (Fin.ext h9))
          refine Finset.card_image_le.trans ((Finset.card_le_card hsub).trans ?_)
          refine (Finset.card_union_le _ _).trans ?_
          have h1 : (if h : 8 < n then ({⟨Sum.inr ⟨idx0, ⟨8, h⟩⟩, fun hm => by have := ((mem_cyc8Set_inr _ _).mp hm).2; dsimp at this; omega⟩} : Finset {w : SUVert q cs1 // w ∉ S}) else ∅).card ≤ 1 := by
            split_ifs <;> simp
          have h2 : (if h : 9 < n then ({⟨Sum.inr ⟨idx0, ⟨9, h⟩⟩, fun hm => by have := ((mem_cyc8Set_inr _ _).mp hm).2; dsimp at this; omega⟩} : Finset {w : SUVert q cs1 // w ∉ S}) else ∅).card ≤ 1 := by
            split_ifs <;> simp
          omega
        have hbad6 : (badOut 6).card ≤ 1 := by
          let T : Finset {w : SUVert q cs1 // w ∉ S} :=
            if h : 8 < n then {⟨Sum.inr ⟨idx0, ⟨8, h⟩⟩, fun hm => by have := ((mem_cyc8Set_inr _ _).mp hm).2; dsimp at this; omega⟩} else ∅
          have hsub : (Finset.univ.filter fun u : {w : SUVert q cs1 // w ∉ S} =>
              (SUGraph q cs1).Adj (v 6) u.1) ⊆ T := by
            intro ⟨u, hu⟩ hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            cases u with
            | inl _ => simp only [SUGraph, v] at hmem
            | inr p =>
              rcases p with ⟨j, b⟩
              obtain ⟨rfl, hadj⟩ := hmem
              have hb8 : 8 ≤ b.1 := by
                by_contra hlt; exact hu ((mem_cyc8Set_inr idx0 b).mpr ⟨rfl, by omega⟩)
              have hnb := (cycSq_neighbors_bound hn8 ⟨6, by omega⟩ b hadj).2.1 rfl
              rcases hnb with hlt | h8
              · omega
              · have hn8' : 8 < n := by have := b.isLt; change b.1 < n at this; omega
                simp only [T, hn8', ↓reduceDIte, Finset.mem_singleton]
                apply Subtype.ext; apply congrArg Sum.inr
                exact Sigma.ext rfl (heq_of_eq (Fin.ext h8))
          refine Finset.card_image_le.trans ((Finset.card_le_card hsub).trans ?_)
          simp only [T]; split_ifs <;> simp
        -- Step 1: Pick `c7` for `v 7` and `c6` for `v 6`
        have hA7 : 0 < (L (v 7) \ badOut 7).card := by
          have h1 := Finset.le_card_sdiff (badOut 7) (L (v 7))
          have h2 := hL (v 7); omega
        obtain ⟨c7, hc7⟩ := Finset.card_pos.mp hA7
        obtain ⟨hc7L, hc7bad⟩ := Finset.mem_sdiff.mp hc7
        have hA6 : 0 < ((L (v 6) \ badOut 6).erase c7).card := by
          have h1 := Finset.le_card_sdiff (badOut 6) (L (v 6))
          have h2 := Finset.pred_card_le_card_erase (a := c7) (s := L (v 6) \ badOut 6)
          have h3 := hL (v 6); omega
        obtain ⟨c6, hc6⟩ := Finset.card_pos.mp hA6
        obtain ⟨hc67, hc6'⟩ := Finset.mem_erase.mp hc6
        obtain ⟨hc6L, hc6bad⟩ := Finset.mem_sdiff.mp hc6'
        -- Determine the color `colPrev` of `v_{n-1}` (either `v 7` if `n = 8`, or in `H - S` if `n > 8`)
        let colPrev : ℕ :=
          if h8 : n = 8 then c7
          else c₀ ⟨Sum.inr ⟨idx0, ⟨n - 1, by change n - 1 < n; omega⟩⟩,
            fun hm => by have := ((mem_cyc8Set_inr _ _).mp hm).2; dsimp at this; omega⟩
        let L1' : Finset ℕ := (L (v 1)).erase colPrev
        -- Pick `c2star ∈ L (v 2)` such that `4 ≤ L1'.card ∨ c2star ∉ L1'`
        have hex2star : ∃ c2star ∈ L (v 2), 4 ≤ L1'.card ∨ c2star ∉ L1' := by
          by_cases h4 : 4 ≤ L1'.card
          · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := hL (v 2); omega : 0 < (L (v 2)).card)
            exact ⟨x, hx, Or.inl h4⟩
          · have hne : (L (v 2) \ L1').Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
              have h1 := Finset.card_le_card hsub
              have h2 := hL (v 2); omega
            obtain ⟨x, hx⟩ := hne
            rw [Finset.mem_sdiff] at hx
            exact ⟨x, hx.1, Or.inr hx.2⟩
        obtain ⟨c2star, hc2starL, hc2starSpec⟩ := hex2star
        -- Step 2: Pick `c4` avoiding `{c6, c7, c2star}` and `c5` avoiding `{c6, c7, c4}`
        have hA4 : 0 < (L (v 4) \ ({c6, c7, c2star} : Finset ℕ)).card := by
          have h1 := Finset.le_card_sdiff ({c6, c7, c2star} : Finset ℕ) (L (v 4))
          have h2 : ({c6, c7, c2star} : Finset ℕ).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          have h3 := hL (v 4); omega
        obtain ⟨c4, hc4⟩ := Finset.card_pos.mp hA4
        obtain ⟨hc4L, hc4not⟩ := Finset.mem_sdiff.mp hc4
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc4not
        have hA5 : 0 < (L (v 5) \ ({c6, c7, c4} : Finset ℕ)).card := by
          have h1 := Finset.le_card_sdiff ({c6, c7, c4} : Finset ℕ) (L (v 5))
          have h2 : ({c6, c7, c4} : Finset ℕ).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          have h3 := hL (v 5); omega
        obtain ⟨c5, hc5⟩ := Finset.card_pos.mp hA5
        obtain ⟨hc5L, hc5not⟩ := Finset.mem_sdiff.mp hc5
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc5not
        -- Step 3: Build reduced lists `B3, B0, B2, B1` for `{v 3, v 0, v 2, v 1}`
        let colPrev2 : ℕ :=
          if h8 : n = 8 then c6
          else if h9 : n = 9 then c7
          else c₀ ⟨Sum.inr ⟨idx0, ⟨n - 2, by change n - 2 < n; omega⟩⟩,
            fun hm => by have := ((mem_cyc8Set_inr _ _).mp hm).2; dsimp at this; omega⟩
        let B3 : Finset ℕ := (L (v 3) \ {c4, c5})
        let B0 : Finset ℕ := (L (v 0) \ {colPrev, colPrev2})
        let B2 : Finset ℕ := (L (v 2)).erase c4
        let B1 : Finset ℕ := L1'
        have hB3 : 1 ≤ B3.card := by
          dsimp only [B3]
          have h1 := Finset.le_card_sdiff ({c4, c5} : Finset ℕ) (L (v 3))
          have h2 := Finset.card_le_two (a := c4) (b := c5)
          have h3 := hL (v 3); omega
        have hB0 : 2 ≤ B0.card := by
          dsimp only [B0]
          have h1 := Finset.le_card_sdiff ({colPrev, colPrev2} : Finset ℕ) (L (v 0))
          have h2 := Finset.card_le_two (a := colPrev) (b := colPrev2)
          have h3 := hL (v 0); omega
        have hB2 : 3 ≤ B2.card := by
          dsimp only [B2]
          have h1 := Finset.pred_card_le_card_erase (a := c4) (s := L (v 2))
          have h2 := hL (v 2); omega
        have hB1 : 3 ≤ B1.card := by
          dsimp only [B1, L1']
          have h1 := Finset.pred_card_le_card_erase (a := colPrev) (s := L (v 1))
          have h2 := hL (v 1); omega
        have hB12 : 4 ≤ B1.card ∨ B2 ≠ B1 := by
          rcases hc2starSpec with h4 | hnot
          · exact Or.inl h4
          · right
            intro heq
            have hmem : c2star ∈ B2 := Finset.mem_erase.mpr ⟨fun h => hc4not.2.2 h.symm, hc2starL⟩
            rw [heq] at hmem
            exact hnot hmem
        obtain ⟨c3, c0, c2, c1, hc3B, hc0B, hc2B, hc1B,
            h30, h32, h31, h02, h01, h21⟩ :=
          lem_distinct4_pelsmajer B3 B0 B2 B1 hB3 hB0 hB2 hB1 hB12
        -- Assemble coloring `c₁` on `S`
        let cols8 : Fin 8 → ℕ := ![c0, c1, c2, c3, c4, c5, c6, c7]
        let toIdx8 : {w : SUVert q cs1 // w ∈ S} → Fin 8 := fun ⟨w, hw⟩ =>
          match w, hw with
          | Sum.inl a, hw => False.elim (mem_cyc8Set_inl a hw)
          | Sum.inr ⟨i, a⟩, hw => ⟨a.1, ((mem_cyc8Set_inr i a).mp hw).2⟩
        have htoIdx8_inj : Function.Injective toIdx8 := by
          intro ⟨x, hx⟩ ⟨y, hy⟩ heq
          cases x with
          | inl a => exact False.elim (mem_cyc8Set_inl a hx)
          | inr p₁ =>
            cases y with
            | inl a => exact False.elim (mem_cyc8Set_inl a hy)
            | inr p₂ =>
              rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
              have h1 := (mem_cyc8Set_inr i₁ a₁).mp hx
              have h2 := (mem_cyc8Set_inr i₂ a₂).mp hy
              rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩
              apply Subtype.ext; apply congrArg Sum.inr
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun z : Fin 8 => z.1) heq)))
        let c₁ : {w : SUVert q cs1 // w ∈ S} → ℕ := fun x => cols8 (toIdx8 x)
        have hc3s := Finset.mem_sdiff.mp hc3B
        have hc0s := Finset.mem_sdiff.mp hc0B
        have hc2s := Finset.mem_erase.mp hc2B
        have hc1s := Finset.mem_erase.mp hc1B
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc3s hc0s
        have hfirst4 : ∀ i j : Fin 8, i.1 < 4 → j.1 < 4 → i ≠ j → cols8 i ≠ cols8 j := by
          intro i j hi hj hij
          fin_cases i <;> fin_cases j <;> simp at hi hj hij <;> simp [cols8] <;>
            first | exact h01 | exact h02 | exact h30.symm | exact h01.symm
                  | exact h21.symm | exact h31.symm | exact h02.symm | exact h21
                  | exact h32.symm | exact h30 | exact h31 | exact h32
        have hlast4 : ∀ i j : Fin 8, 4 ≤ i.1 → 4 ≤ j.1 → i ≠ j → cols8 i ≠ cols8 j := by
          intro i j hi hj hij
          fin_cases i <;> fin_cases j <;> simp at hi hj hij <;> simp [cols8] <;>
            first | exact Ne.symm hc5not.2.2 | exact hc4not.1 | exact hc4not.2.1
                  | exact hc5not.2.2 | exact hc5not.1 | exact hc5not.2.1
                  | exact Ne.symm hc4not.1 | exact Ne.symm hc5not.1 | exact hc67
                  | exact Ne.symm hc4not.2.1 | exact Ne.symm hc5not.2.1 | exact Ne.symm hc67
        refine eq4_gpelsmajer (SUGraph q cs1) L S 2 hScard c₀ hc₀ c₁ ?_ ?_ ?_ ?_
        · -- List membership on `S`
          intro ⟨w, hw⟩
          cases w with
          | inl a => exact False.elim (mem_cyc8Set_inl a hw)
          | inr p =>
            rcases p with ⟨i, a⟩
            have hwa := (mem_cyc8Set_inr i a).mp hw
            have hi : i = idx0 := hwa.1
            have ha8 : a.1 < 8 := hwa.2
            subst hi
            have hidx : toIdx8 ⟨Sum.inr ⟨idx0, a⟩, hw⟩ = ⟨a.1, ha8⟩ := rfl
            simp only [c₁, hidx]
            have hveq : (Sum.inr ⟨idx0, a⟩ : SUVert q cs1) = v ⟨a.1, ha8⟩ := by
              apply congrArg Sum.inr; exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
            rw [hveq]
            generalize (⟨a.1, ha8⟩ : Fin 8) = k
            fin_cases k <;> simp [cols8, hc0s.1, hc1s.2, hc2s.2, hc3s.1, hc4L, hc5L, hc6L, hc7L]
        · -- No conflict between `S` and `H - S`
          intro ⟨w, hw⟩ ⟨u, hu⟩ hadj heq
          cases w with
          | inl a => exact False.elim (mem_cyc8Set_inl a hw)
          | inr p₁ =>
            cases u with
            | inl _ => simp only [SUGraph] at hadj
            | inr p₂ =>
              rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
              have hwa1 := (mem_cyc8Set_inr i₁ a₁).mp hw
              have hi1 : i₁ = idx0 := hwa1.1
              have ha1 : a₁.1 < 8 := hwa1.2
              subst hi1
              obtain ⟨rfl, hadjC⟩ := hadj
              have ha2 : 8 ≤ a₂.1 := by
                by_contra hlt; exact hu ((mem_cyc8Set_inr idx0 a₂).mpr ⟨rfl, by omega⟩)
              have hnb := cycSq_neighbors_bound hn8 a₁ a₂ hadjC
              have hveq : (Sum.inr ⟨idx0, a₁⟩ : SUVert q cs1) = v ⟨a₁.1, ha1⟩ := by
                apply congrArg Sum.inr; exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
              have hidx : toIdx8 ⟨Sum.inr ⟨idx0, a₁⟩, hw⟩ = ⟨a₁.1, ha1⟩ := rfl
              simp only [c₁, hidx] at heq
              have hcases : a₁.1 = 0 ∨ a₁.1 = 1 ∨ a₁.1 = 2 ∨ a₁.1 = 3 ∨
                  a₁.1 = 4 ∨ a₁.1 = 5 ∨ a₁.1 = 6 ∨ a₁.1 = 7 := by omega
              rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
              · -- `a₁ = 0`: `a₂ = n - 1` or `n - 2`
                have h0nb := hnb.2.2.2.2.2.2.2 h0
                have hfin0 : (⟨a₁.1, ha1⟩ : Fin 8) = 0 := Fin.ext h0
                rw [hfin0] at heq; simp only [cols8, Matrix.cons_val_zero] at heq
                rcases h0nb with hlt | hn1 | hn2
                · omega
                · have hne8 : n ≠ 8 := by omega
                  have hsub : (⟨Sum.inr ⟨idx0, a₂⟩, hu⟩ : {w : SUVert q cs1 // w ∉ S}) =
                      ⟨Sum.inr ⟨idx0, ⟨n - 1, by change n - 1 < n; omega⟩⟩,
                        fun hm => by have := ((mem_cyc8Set_inr _ _).mp hm).2; dsimp at this; omega⟩ := by
                    apply Subtype.ext; apply congrArg Sum.inr
                    exact Sigma.ext rfl (heq_of_eq (Fin.ext hn1))
                  rw [hsub] at heq
                  exact hc0s.2.1 (by simpa [colPrev, hne8] using heq)
                · have hne8 : n ≠ 8 := by omega
                  have hne9 : n ≠ 9 := by omega
                  have hsub : (⟨Sum.inr ⟨idx0, a₂⟩, hu⟩ : {w : SUVert q cs1 // w ∉ S}) =
                      ⟨Sum.inr ⟨idx0, ⟨n - 2, by change n - 2 < n; omega⟩⟩,
                        fun hm => by have := ((mem_cyc8Set_inr _ _).mp hm).2; dsimp at this; omega⟩ := by
                    apply Subtype.ext; apply congrArg Sum.inr
                    exact Sigma.ext rfl (heq_of_eq (Fin.ext hn2))
                  rw [hsub] at heq
                  exact hc0s.2.2 (by simpa [colPrev2, hne8, hne9] using heq)
              · -- `a₁ = 1`: `a₂ = n - 1`
                have h1nb := hnb.2.2.2.2.2.2.1 h1
                have hfin1 : (⟨a₁.1, ha1⟩ : Fin 8) = 1 := Fin.ext h1
                rw [hfin1] at heq; simp only [cols8, Matrix.cons_val_one] at heq
                rcases h1nb with hlt | hn1
                · omega
                · have hne8 : n ≠ 8 := by omega
                  have hsub : (⟨Sum.inr ⟨idx0, a₂⟩, hu⟩ : {w : SUVert q cs1 // w ∉ S}) =
                      ⟨Sum.inr ⟨idx0, ⟨n - 1, by change n - 1 < n; omega⟩⟩,
                        fun hm => by have := ((mem_cyc8Set_inr _ _).mp hm).2; dsimp at this; omega⟩ := by
                    apply Subtype.ext; apply congrArg Sum.inr
                    exact Sigma.ext rfl (heq_of_eq (Fin.ext hn1))
                  rw [hsub] at heq
                  exact hc1s.1 (by simpa [colPrev, hne8] using heq)
              · have := hnb.2.2.2.2.2.1 h2; omega
              · have := hnb.2.2.2.2.1 h3; omega
              · have := hnb.2.2.2.1 h4; omega
              · have := hnb.2.2.1 h5; omega
              · -- `a₁ = 6`: in `badOut 6`
                have hfin6 : (⟨a₁.1, ha1⟩ : Fin 8) = 6 := Fin.ext h6
                rw [hfin6] at heq; simp only [cols8] at heq
                apply hc6bad
                refine Finset.mem_image.mpr ⟨⟨Sum.inr ⟨idx0, a₂⟩, hu⟩, ?_, heq.symm⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [← hfin6, ← hveq]; exact ⟨rfl, hadjC⟩
              · -- `a₁ = 7`: in `badOut 7`
                have hfin7 : (⟨a₁.1, ha1⟩ : Fin 8) = 7 := Fin.ext h7
                rw [hfin7] at heq; simp only [cols8] at heq
                apply hc7bad
                refine Finset.mem_image.mpr ⟨⟨Sum.inr ⟨idx0, a₂⟩, hu⟩, ?_, heq.symm⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [← hfin7, ← hveq]; exact ⟨rfl, hadjC⟩
        · -- Properness inside `S`
          intro ⟨x, hx⟩ ⟨y, hy⟩ hadj heq
          cases x with
          | inl a => exact False.elim (mem_cyc8Set_inl a hx)
          | inr p₁ =>
            cases y with
            | inl a => exact False.elim (mem_cyc8Set_inl a hy)
            | inr p₂ =>
              rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
              have hwx := (mem_cyc8Set_inr i₁ a₁).mp hx
              have hwy := (mem_cyc8Set_inr i₂ a₂).mp hy
              have hi1 : i₁ = idx0 := hwx.1
              have ha1 : a₁.1 < 8 := hwx.2
              have ha2 : a₂.1 < 8 := hwy.2
              subst hi1
              obtain ⟨rfl, hadjC⟩ := hadj
              have hne : a₁.1 ≠ a₂.1 := fun h => hadjC.1 (Fin.ext h)
              have hnb1 := cycSq_neighbors_bound hn8 a₁ a₂ hadjC
              have hnb2 := cycSq_neighbors_bound hn8 a₂ a₁ hadjC.symm
              have hidx1 : toIdx8 ⟨Sum.inr ⟨idx0, a₁⟩, hx⟩ = ⟨a₁.1, ha1⟩ := rfl
              have hidx2 : toIdx8 ⟨Sum.inr ⟨idx0, a₂⟩, hy⟩ = ⟨a₂.1, ha2⟩ := rfl
              simp only [c₁, hidx1, hidx2] at heq
              by_cases h1 : a₁.1 < 4
              · by_cases h2 : a₂.1 < 4
                · exact hfirst4 ⟨a₁.1, ha1⟩ ⟨a₂.1, ha2⟩ h1 h2 (fun h => hne (congrArg (fun z : Fin 8 => z.1) h)) heq
                · -- `a₁ < 4 ≤ a₂ < 8`
                  have hc : a₁.1 = 0 ∨ a₁.1 = 1 ∨ a₁.1 = 2 ∨ a₁.1 = 3 := by omega
                  rcases hc with h0 | h1' | h2' | h3'
                  · have h0nb := hnb1.2.2.2.2.2.2.2 h0
                    have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 0 := Fin.ext h0
                    rw [hf1] at heq
                    rcases h0nb with hlt | hn1 | hn2
                    · omega
                    · have h8 : n = 8 := by omega
                      have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 7 := Fin.ext (by dsimp; omega)
                      rw [hf2] at heq; simp only [cols8] at heq
                      exact hc0s.2.1 (by simpa [colPrev, h8] using heq)
                    · by_cases h8 : n = 8
                      · have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 6 := Fin.ext (by dsimp; omega)
                        rw [hf2] at heq; simp only [cols8] at heq
                        exact hc0s.2.2 (by simpa [colPrev2, h8] using heq)
                      · have h9 : n = 9 := by omega
                        have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 7 := Fin.ext (by dsimp; omega)
                        rw [hf2] at heq; simp only [cols8] at heq
                        exact hc0s.2.2 (by simpa [colPrev2, h8, h9] using heq)
                  · have h1nb := hnb1.2.2.2.2.2.2.1 h1'
                    have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 1 := Fin.ext h1'
                    rw [hf1] at heq
                    rcases h1nb with hlt | hn1
                    · omega
                    · have h8 : n = 8 := by omega
                      have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 7 := Fin.ext (by dsimp; omega)
                      rw [hf2] at heq; simp only [cols8] at heq
                      exact hc1s.1 (by simpa [colPrev, h8] using heq)
                  · have h2nb := hnb1.2.2.2.2.2.1 h2'
                    have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 2 := Fin.ext h2'
                    rw [hf1] at heq
                    rcases h2nb with hlt | h4
                    · omega
                    · have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 4 := Fin.ext h4
                      rw [hf2] at heq; simp only [cols8] at heq
                      exact hc2s.1 heq
                  · have h3nb := hnb1.2.2.2.2.1 h3'
                    have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 3 := Fin.ext h3'
                    rw [hf1] at heq
                    rcases h3nb with hlt | h4 | h5
                    · omega
                    · have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 4 := Fin.ext h4
                      rw [hf2] at heq; simp only [cols8] at heq
                      exact hc3s.2.1 heq
                    · have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 5 := Fin.ext h5
                      rw [hf2] at heq; simp only [cols8] at heq
                      exact hc3s.2.2 heq
              · by_cases h2 : a₂.1 < 4
                · -- Symmetric: `a₂ < 4 ≤ a₁ < 8`
                  have hc : a₂.1 = 0 ∨ a₂.1 = 1 ∨ a₂.1 = 2 ∨ a₂.1 = 3 := by omega
                  rcases hc with h0 | h1' | h2' | h3'
                  · have h0nb := hnb2.2.2.2.2.2.2.2 h0
                    have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 0 := Fin.ext h0
                    rw [hf2] at heq
                    rcases h0nb with hlt | hn1 | hn2
                    · omega
                    · have h8 : n = 8 := by omega
                      have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 7 := Fin.ext (by dsimp; omega)
                      rw [hf1] at heq; simp only [cols8] at heq
                      exact hc0s.2.1 (by simpa [colPrev, h8] using heq.symm)
                    · by_cases h8 : n = 8
                      · have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 6 := Fin.ext (by dsimp; omega)
                        rw [hf1] at heq; simp only [cols8] at heq
                        exact hc0s.2.2 (by simpa [colPrev2, h8] using heq.symm)
                      · have h9 : n = 9 := by omega
                        have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 7 := Fin.ext (by dsimp; omega)
                        rw [hf1] at heq; simp only [cols8] at heq
                        exact hc0s.2.2 (by simpa [colPrev2, h8, h9] using heq.symm)
                  · have h1nb := hnb2.2.2.2.2.2.2.1 h1'
                    have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 1 := Fin.ext h1'
                    rw [hf2] at heq
                    rcases h1nb with hlt | hn1
                    · omega
                    · have h8 : n = 8 := by omega
                      have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 7 := Fin.ext (by dsimp; omega)
                      rw [hf1] at heq; simp only [cols8] at heq
                      exact hc1s.1 (by simpa [colPrev, h8] using heq.symm)
                  · have h2nb := hnb2.2.2.2.2.2.1 h2'
                    have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 2 := Fin.ext h2'
                    rw [hf2] at heq
                    rcases h2nb with hlt | h4
                    · omega
                    · have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 4 := Fin.ext h4
                      rw [hf1] at heq; simp only [cols8] at heq
                      exact hc2s.1 heq.symm
                  · have h3nb := hnb2.2.2.2.2.1 h3'
                    have hf2 : (⟨a₂.1, ha2⟩ : Fin 8) = 3 := Fin.ext h3'
                    rw [hf2] at heq
                    rcases h3nb with hlt | h4 | h5
                    · omega
                    · have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 4 := Fin.ext h4
                      rw [hf1] at heq; simp only [cols8] at heq
                      exact hc3s.2.1 heq.symm
                    · have hf1 : (⟨a₁.1, ha1⟩ : Fin 8) = 5 := Fin.ext h5
                      rw [hf1] at heq; simp only [cols8] at heq
                      exact hc3s.2.2 heq.symm
                · exact hlast4 ⟨a₁.1, ha1⟩ ⟨a₂.1, ha2⟩ (by dsimp; omega) (by dsimp; omega)
                    (fun h => hne (congrArg (fun z : Fin 8 => z.1) h)) heq
        · -- Every color appears at most twice on `S` (at most once on `{0..3}`, once on `{4..7}`)
          intro col
          have hcard_le :
              (Finset.univ.filter fun x : {w : SUVert q cs1 // w ∈ S} => c₁ x = col).card ≤
              (Finset.univ.filter fun k : Fin 8 => cols8 k = col).card := by
            refine Finset.card_le_card_of_injOn toIdx8 ?_ ?_
            · intro x hx
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact hx
            · intro x _ y _ hxy
              exact htoIdx8_inj hxy
          refine hcard_le.trans ?_
          have hsplit : (Finset.univ.filter fun k : Fin 8 => cols8 k = col) =
              (Finset.univ.filter fun k : Fin 8 => k.1 < 4 ∧ cols8 k = col) ∪
              (Finset.univ.filter fun k : Fin 8 => 4 ≤ k.1 ∧ cols8 k = col) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            omega
          rw [hsplit]
          refine (Finset.card_union_le _ _).trans ?_
          have hle1 : (Finset.univ.filter fun k : Fin 8 => k.1 < 4 ∧ cols8 k = col).card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro i hi j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            by_contra hne
            exact hfirst4 i j hi.1 hj.1 hne (hi.2.trans hj.2.symm)
          have hle2 : (Finset.univ.filter fun k : Fin 8 => 4 ≤ k.1 ∧ cols8 k = col).card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro i hi j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            by_contra hne
            exact hlast4 i j hi.1 hj.1 hne (hi.2.trans hj.2.symm)
          omega

private lemma eq4_su_single_cyc6 {q : ℕ} (hq3 : q ≤ 3) : Eq4Choosable (SUGraph q [6]) := by
          classical
          intro L hL
          let L₁ : Fin 6 → Finset ℕ := fun i => L (Sum.inr ⟨⟨0, by simp⟩, i⟩)
          obtain ⟨c₁, C, hc1L, hc1P, hCcard, hCspec⟩ :=
            cyc6_color_at_most_two_pairs L₁ (fun i => hL _)
          have hfin1_eq : ∀ j : Fin ([6] : List ℕ).length, j = ⟨0, by simp⟩ := fun j =>
            Fin.ext (by change j.1 = 0; have hj := j.isLt; simp only [List.length_singleton] at hj; omega)
          by_cases hq2 : q ≤ 2
          · -- `N = q + 6 ∈ {6, 7, 8}`, cap is 2; color `P_q^2` distinctly avoiding `C`
            have hq_col : ∃ cq : Fin q → ℕ,
                (∀ a, cq a ∈ L (Sum.inl a) \ C) ∧ Function.Injective cq := by
              have hind : ∀ m : ℕ, (hm : m ≤ q) →
                  ∃ f : Fin m → ℕ,
                    (∀ i : Fin m, f i ∈ L (Sum.inl ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) \ C) ∧
                    Function.Injective f := by
                intro m
                induction m with
                | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
                | succ m ihm =>
                  intro hm
                  obtain ⟨f, hfL, hfinj⟩ := ihm (Nat.le_of_succ_le hm)
                  let used : Finset ℕ := Finset.univ.image f
                  have hu : used.card ≤ m := Finset.card_image_le.trans (by simp)
                  have hne : ((L (Sum.inl ⟨m, hm⟩) \ C) \ used).Nonempty := by
                    rw [Finset.nonempty_iff_ne_empty]
                    intro hemp
                    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
                    have h1 := Finset.le_card_sdiff C (L (Sum.inl ⟨m, hm⟩))
                    have h2 := Finset.card_le_card hsub
                    have h3 := hL (Sum.inl ⟨m, hm⟩); omega
                  obtain ⟨col, hcol⟩ := hne
                  rw [Finset.mem_sdiff] at hcol
                  refine ⟨fun i => if h : i.1 < m then f ⟨i.1, h⟩ else col, ?_, ?_⟩
                  · intro i; dsimp; split_ifs with h
                    · exact hfL ⟨i.1, h⟩
                    · have : i.1 = m := by have := i.isLt; omega
                      have hfin : (⟨i.1, lt_of_lt_of_le i.isLt hm⟩ : Fin q) = ⟨m, hm⟩ := Fin.ext this
                      simpa [hfin] using hcol.1
                  · intro i j hij
                    dsimp at hij
                    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
                    · simp only [hi, hj, ↓reduceDIte] at hij
                      exact Fin.ext (congrArg (fun z : Fin m => z.1) (hfinj hij))
                    · simp only [hi, hj, ↓reduceDIte] at hij
                      exact False.elim (hcol.2 (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩))
                    · simp only [hi, hj, ↓reduceDIte] at hij
                      exact False.elim (hcol.2 (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩))
                    · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
              obtain ⟨f, hfL, hfinj⟩ := hind q le_rfl
              exact ⟨f, fun a => by simpa using hfL a, hfinj⟩
            obtain ⟨cq, hcqL, hcqInj⟩ := hq_col
            let c : SUVert q [6] → ℕ
              | Sum.inl a => cq a
              | Sum.inr ⟨j, i⟩ => c₁ (Fin.cast (by rw [hfin1_eq j]; rfl) i)
            refine ⟨c, ?_, ?_, ?_⟩
            · intro w; cases w with
              | inl a => exact (Finset.mem_sdiff.mp (hcqL a)).1
              | inr p =>
                rcases p with ⟨j, i⟩
                have hj := hfin1_eq j
                subst hj
                simpa [c, L₁] using hc1L i
            · intro x y hxy
              cases x with
              | inl a =>
                cases y with
                | inl b => exact fun heq => hxy.1 (hcqInj heq)
                | inr _ => exact False.elim hxy
              | inr p₁ =>
                cases y with
                | inl _ => exact False.elim hxy
                | inr p₂ =>
                  rcases p₁ with ⟨j₁, i₁⟩; rcases p₂ with ⟨j₂, i₂⟩
                  obtain ⟨rfl, hadj⟩ := hxy
                  have hj := hfin1_eq j₁
                  subst hj
                  simpa [c] using hc1P i₁ i₂ ((cycSq6_eq_cyc6 i₁ i₂).mp hadj)
            · intro col
              have hcard_tot : Fintype.card (SUVert q [6]) = q + 6 := by
                rw [card_suVert]; simp
              rw [hcard_tot]
              let emb : Fin 6 ↪ SUVert q [6] :=
                ⟨fun i => Sum.inr ⟨⟨0, by simp⟩, i⟩, fun a b h => by
                  injection h with h'
                  exact eq_of_heq (Sigma.mk.inj h').2⟩
              have hsplit :
                  (Finset.univ.filter fun w : SUVert q [6] => c w = col).card =
                  (Finset.univ.filter fun a : Fin q => cq a = col).card +
                  (Finset.univ.filter fun i : Fin 6 => c₁ i = col).card := by
                have h1 : (Finset.univ.filter fun w : SUVert q [6] => c w = col) =
                    (Finset.univ.filter fun a : Fin q => cq a = col).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                    (Finset.univ.filter fun i : Fin 6 => c₁ i = col).map emb := by
                  ext w; cases w with
                  | inl a => simp [c, emb]
                  | inr p =>
                    rcases p with ⟨j, i⟩
                    have hj := hfin1_eq j
                    subst hj
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                      Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
                      exists_false, false_or, emb, c, Fin.cast_refl]
                    constructor
                    · intro h; exact ⟨i, h, rfl⟩
                    · rintro ⟨i', hi', heq⟩
                      have h' := emb.injective heq
                      exact h' ▸ hi'
                rw [h1, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
                rw [Finset.disjoint_left]
                intro w hw1 hw2
                simp [emb] at hw1 hw2
                rcases hw1 with ⟨a, _, rfl⟩
                rcases hw2 with ⟨i, _, h⟩
                cases h
              rw [hsplit]
              by_cases hcolC : col ∈ C
              · have hq0 : (Finset.univ.filter fun a : Fin q => cq a = col).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro a _ heq
                  exact (Finset.mem_sdiff.mp (hcqL a)).2 (heq ▸ hcolC)
                have hc2 := cyc6_color_count_le_two hc1P col
                omega
              · have hq1 : (Finset.univ.filter fun a : Fin q => cq a = col).card ≤ 1 := by
                  refine Finset.card_le_one.mpr ?_
                  intro a ha b hb
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                  exact hcqInj (ha.trans hb.symm)
                have hc1 := hCspec col hcolC
                omega
          · -- `q = 3`, `N = 9`, cap is 3; color `P_3^2` with 3 distinct colors
            have hq3' : q = 3 := by omega
            subst hq3'
            obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (by have := hL (Sum.inl 0); omega : 0 < (L (Sum.inl 0)).card)
            have h1' : 0 < ((L (Sum.inl 1)).erase c0).card := by
              have hp := Finset.pred_card_le_card_erase (a := c0) (s := L (Sum.inl 1))
              have hl := hL (Sum.inl 1); omega
            obtain ⟨c1', hc1'⟩ := Finset.card_pos.mp h1'
            obtain ⟨h10, hc1'L⟩ := Finset.mem_erase.mp hc1'
            have h2' : 0 < (((L (Sum.inl 2)).erase c0).erase c1').card := by
              have hp1 := Finset.pred_card_le_card_erase (a := c0) (s := L (Sum.inl 2))
              have hp2 := Finset.pred_card_le_card_erase (a := c1') (s := (L (Sum.inl 2)).erase c0)
              have hl := hL (Sum.inl 2); omega
            obtain ⟨c2', hc2'⟩ := Finset.card_pos.mp h2'
            obtain ⟨h21, hc2''⟩ := Finset.mem_erase.mp hc2'
            obtain ⟨h20, hc2'L⟩ := Finset.mem_erase.mp hc2''
            let cq : Fin 3 → ℕ := ![c0, c1', c2']
            have hcqInj : Function.Injective cq := by
              intro a b hab
              fin_cases a <;> fin_cases b <;> simp [cq] at hab ⊢ <;>
                first | exact False.elim (h10.symm hab) | exact False.elim (h20.symm hab)
                      | exact False.elim (h10 hab) | exact False.elim (h21.symm hab)
                      | exact False.elim (h20 hab) | exact False.elim (h21 hab)
            let c : SUVert 3 [6] → ℕ
              | Sum.inl a => cq a
              | Sum.inr ⟨j, i⟩ => c₁ (Fin.cast (by rw [hfin1_eq j]; rfl) i)
            refine ⟨c, ?_, ?_, ?_⟩
            · intro w; cases w with
              | inl a => fin_cases a <;> simp [c, cq, hc0, hc1'L, hc2'L]
              | inr p =>
                rcases p with ⟨j, i⟩
                have hj := hfin1_eq j
                subst hj
                simpa [c, L₁] using hc1L i
            · intro x y hxy
              cases x with
              | inl a =>
                cases y with
                | inl b => exact fun heq => hxy.1 (hcqInj heq)
                | inr _ => exact False.elim hxy
              | inr p₁ =>
                cases y with
                | inl _ => exact False.elim hxy
                | inr p₂ =>
                  rcases p₁ with ⟨j₁, i₁⟩; rcases p₂ with ⟨j₂, i₂⟩
                  obtain ⟨rfl, hadj⟩ := hxy
                  have hj := hfin1_eq j₁
                  subst hj
                  simpa [c] using hc1P i₁ i₂ ((cycSq6_eq_cyc6 i₁ i₂).mp hadj)
            · intro col
              have hcard_tot : Fintype.card (SUVert 3 [6]) = 9 := by
                rw [card_suVert]; simp
              rw [hcard_tot]
              let emb : Fin 6 ↪ SUVert 3 [6] :=
                ⟨fun i => Sum.inr ⟨⟨0, by simp⟩, i⟩, fun a b h => by
                  injection h with h'
                  exact eq_of_heq (Sigma.mk.inj h').2⟩
              have hsplit :
                  (Finset.univ.filter fun w : SUVert 3 [6] => c w = col).card =
                  (Finset.univ.filter fun a : Fin 3 => cq a = col).card +
                  (Finset.univ.filter fun i : Fin 6 => c₁ i = col).card := by
                have h1 : (Finset.univ.filter fun w : SUVert 3 [6] => c w = col) =
                    (Finset.univ.filter fun a : Fin 3 => cq a = col).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                    (Finset.univ.filter fun i : Fin 6 => c₁ i = col).map emb := by
                  ext w; cases w with
                  | inl a => simp [c, emb]
                  | inr p =>
                    rcases p with ⟨j, i⟩
                    have hj := hfin1_eq j
                    subst hj
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                      Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
                      exists_false, false_or, emb, c, Fin.cast_refl]
                    constructor
                    · intro h; exact ⟨i, h, rfl⟩
                    · rintro ⟨i', hi', heq⟩
                      have h' := emb.injective heq
                      exact h' ▸ hi'
                rw [h1, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
                rw [Finset.disjoint_left]
                intro w hw1 hw2
                simp [emb] at hw1 hw2
                rcases hw1 with ⟨a, _, rfl⟩
                rcases hw2 with ⟨i, _, h⟩
                cases h
              rw [hsplit]
              have hq1 : (Finset.univ.filter fun a : Fin 3 => cq a = col).card ≤ 1 := by
                refine Finset.card_le_one.mpr ?_
                intro a ha b hb
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                exact hcqInj (ha.trans hb.symm)
              have hc2 := cyc6_color_count_le_two hc1P col
              omega

private lemma eq4_su_peel_two_cyc6 {q : ℕ} {cs'' : List ℕ}
    (hIH : Eq4Choosable (SUGraph q cs'')) : Eq4Choosable (SUGraph q (6 :: 6 :: cs'')) := by
          classical
          let cs2 := 6 :: 6 :: cs''
          let idx0 : Fin cs2.length := ⟨0, Nat.zero_lt_succ _⟩
          let idx1 : Fin cs2.length := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
          intro L hL
          let S : Finset (SUVert q cs2) :=
            Finset.univ.filter fun w =>
              match w with
              | Sum.inl _ => False
              | Sum.inr ⟨i, _⟩ => i.1 < 2
          have hScard : S.card = 4 * 3 := by
            have hbij : S.card = (Finset.univ : Finset (Fin 6 ⊕ Fin 6)).card := by
              refine Finset.card_bij (fun w hw =>
                match w, hw with
                | Sum.inl _, hw => False.elim (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw)
                | Sum.inr ⟨i, a⟩, hw =>
                  if hi : i.1 = 0 then Sum.inl (Fin.cast (by
                    have : i = idx0 := Fin.ext hi; subst this; rfl) a)
                  else Sum.inr (Fin.cast (by
                    have hlt : i.1 < 2 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw; exact hw
                    have : i = idx1 := Fin.ext (by change i.1 = 1; omega); subst this; rfl) a)) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro w₁ hw₁ w₂ hw₂ heq
                cases w₁ with
                | inl _ => simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁
                | inr p₁ =>
                  cases w₂ with
                  | inl _ => simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
                  | inr p₂ =>
                    rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
                    have hi1 : i₁.1 < 2 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁; exact hw₁
                    have hi2 : i₂.1 < 2 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₂; exact hw₂
                    dsimp at heq
                    by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0
                    · simp only [h1, h2, ↓reduceDIte] at heq
                      have : i₁ = i₂ := Fin.ext (by omega)
                      subst this
                      injection heq with h'
                      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun z : Fin 6 => z.1) h'))))
                    · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
                    · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
                    · simp only [h1, h2, ↓reduceDIte] at heq
                      have : i₁ = i₂ := Fin.ext (by omega)
                      subst this
                      injection heq with h'
                      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun z : Fin 6 => z.1) h'))))
              · intro u _
                cases u with
                | inl a =>
                  refine ⟨Sum.inr ⟨idx0, a⟩,
                    by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; change (0 : ℕ) < 2; omega, ?_⟩
                  dsimp only; rw [dif_pos (rfl : idx0.1 = 0)]; exact congrArg Sum.inl (Fin.ext rfl)
                | inr b =>
                  refine ⟨Sum.inr ⟨idx1, b⟩,
                    by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; change (1 : ℕ) < 2; omega, ?_⟩
                  dsimp only; rw [dif_neg (by change (1 : ℕ) ≠ 0; omega : idx1.1 ≠ 0)]; exact congrArg Sum.inr (Fin.ext rfl)
            simpa using hbij
          let φ : {w : SUVert q cs2 // w ∉ S} ≃ SUVert q cs'' :=
            { toFun := fun ⟨w, hw⟩ =>
                match w, hw with
                | Sum.inl a, _ => Sum.inl a
                | Sum.inr ⟨i, a⟩, hw =>
                  Sum.inr ⟨⟨i.1 - 2, by
                    have hi2 : 2 ≤ i.1 := by
                      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw; exact hw
                    have hilt := i.isLt
                    simp only [cs2, List.length_cons] at hilt
                    omega⟩,
                    Fin.cast (by
                      have hi2 : 2 ≤ i.1 := by
                        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw; exact hw
                      cases i with | mk v hv =>
                        have hv2 : 2 ≤ v := hi2
                        match v with
                        | 0 | 1 => omega
                        | k + 2 => rfl) a⟩
              invFun := fun u =>
                match u with
                | Sum.inl a => ⟨Sum.inl a, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_false_eq_true]⟩
                | Sum.inr ⟨j, b⟩ =>
                  ⟨Sum.inr ⟨⟨j.1 + 2, Nat.add_lt_add_right j.isLt 2⟩, b⟩,
                    by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega⟩
              left_inv := fun ⟨w, hw⟩ => by
                cases w with
                | inl a => rfl
                | inr p =>
                  rcases p with ⟨i, a⟩
                  have hi2 : 2 ≤ i.1 := by
                    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw; exact hw
                  apply Subtype.ext; apply congrArg Sum.inr
                  cases i with | mk v hv =>
                    have hv2 : 2 ≤ v := hi2
                    match v with
                    | 0 | 1 => omega
                    | k + 2 => exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))
              right_inv := fun u => by
                cases u with
                | inl a => rfl
                | inr p =>
                  rcases p with ⟨j, b⟩
                  apply congrArg Sum.inr
                  exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl)) }
          have hhom : ∀ x y : {w : SUVert q cs2 // w ∉ S},
              ((SUGraph q cs2).induce {w | w ∉ S}).Adj x y →
              (SUGraph q cs'').Adj (φ x) (φ y) := by
            intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
            cases x with
            | inl a =>
              cases y with
              | inl b => exact hxy
              | inr _ => exact False.elim hxy
            | inr p₁ =>
              cases y with
              | inl _ => exact False.elim hxy
              | inr p₂ =>
                rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
                obtain ⟨rfl, hadj⟩ := hxy
                have hi2 : 2 ≤ i₁.1 := by
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx; exact hx
                refine ⟨rfl, ?_⟩
                cases i₁ with | mk v hv =>
                  have hv2 : 2 ≤ v := hi2
                  match v with
                  | 0 | 1 => omega
                  | k + 2 => exact hadj
          obtain ⟨c₀, hc₀⟩ := eq4_of_hom_equiv φ hhom hIH (fun u => L u.1) (fun u => hL u.1)
          let L₁ : Fin 6 → Finset ℕ := fun a => L (Sum.inr ⟨idx0, a⟩)
          let L₂ : Fin 6 → Finset ℕ := fun a => L (Sum.inr ⟨idx1, a⟩)
          obtain ⟨c₁', c₂', hc1L, hc1P, hc2L, hc2P, hcnt3⟩ :=
            two_cyc6_color_le_three L₁ L₂ (fun a => hL _) (fun a => hL _)
          let c₁ : {w : SUVert q cs2 // w ∈ S} → ℕ := fun ⟨w, hw⟩ =>
            match w, hw with
            | Sum.inl _, hw => False.elim (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw)
            | Sum.inr ⟨i, a⟩, hw =>
              if hi : i.1 = 0 then
                c₁' (Fin.cast (by have : i = idx0 := Fin.ext hi; subst this; rfl) a)
              else
                c₂' (Fin.cast (by
                  have hlt : i.1 < 2 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw; exact hw
                  have : i = idx1 := Fin.ext (by change i.1 = 1; omega); subst this; rfl) a)
          have hidx1_ne : idx1.1 ≠ 0 := by change (1 : ℕ) ≠ 0; omega
          refine eq4_gpelsmajer (SUGraph q cs2) L S 3 hScard c₀ hc₀ c₁ ?_ ?_ ?_ ?_
          · intro ⟨w, hw⟩
            cases w with
            | inl _ => exact False.elim (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw)
            | inr p =>
              rcases p with ⟨i, a⟩
              have hlt : i.1 < 2 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw; exact hw
              by_cases hi : i.1 = 0
              · have hi0 : i = idx0 := Fin.ext hi
                subst hi0; dsimp only [c₁]; rw [dif_pos (rfl : idx0.1 = 0)]; exact hc1L a
              · have hi1 : i = idx1 := Fin.ext (by change i.1 = 1; omega)
                subst hi1; dsimp only [c₁]; rw [dif_neg hidx1_ne]; exact hc2L a
          · intro ⟨x, hx⟩ ⟨u, hu⟩ hadj
            cases x with
            | inl _ => exact False.elim (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx)
            | inr p₁ =>
              cases u with
              | inl _ => simp only [SUGraph] at hadj
              | inr p₂ =>
                rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
                obtain ⟨rfl, _⟩ := hadj
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx hu; omega
          · intro ⟨x, hx⟩ ⟨y, hy⟩ hadj
            cases x with
            | inl _ => exact False.elim (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx)
            | inr p₁ =>
              cases y with
              | inl _ => exact False.elim (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy)
              | inr p₂ =>
                rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
                obtain ⟨rfl, hadjC⟩ := hadj
                have hlt : i₁.1 < 2 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
                by_cases hi : i₁.1 = 0
                · have hi0 : i₁ = idx0 := Fin.ext hi
                  subst hi0
                  dsimp only [c₁]; rw [dif_pos (rfl : idx0.1 = 0)]
                  exact hc1P a₁ a₂ ((cycSq6_eq_cyc6 a₁ a₂).mp hadjC)
                · have hi1 : i₁ = idx1 := Fin.ext (by change i₁.1 = 1; omega)
                  subst hi1
                  dsimp only [c₁]; rw [dif_neg hidx1_ne]
                  exact hc2P a₁ a₂ ((cycSq6_eq_cyc6 a₁ a₂).mp hadjC)
          · intro col
            let emb0 : Fin 6 ↪ {w : SUVert q cs2 // w ∈ S} :=
              ⟨fun a => ⟨Sum.inr ⟨idx0, a⟩, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; change (0 : ℕ) < 2; omega⟩,
               fun a b h => by
                 have h' := congrArg Subtype.val h
                 dsimp at h'
                 injection h' with h''
                 exact eq_of_heq (Sigma.mk.inj h'').2⟩
            let emb1 : Fin 6 ↪ {w : SUVert q cs2 // w ∈ S} :=
              ⟨fun a => ⟨Sum.inr ⟨idx1, a⟩, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; change (1 : ℕ) < 2; omega⟩,
               fun a b h => by
                 have h' := congrArg Subtype.val h
                 dsimp at h'
                 injection h' with h''
                 exact eq_of_heq (Sigma.mk.inj h'').2⟩
            have hsplit :
                (Finset.univ.filter fun x : {w : SUVert q cs2 // w ∈ S} => c₁ x = col).card =
                (Finset.univ.filter fun a : Fin 6 => c₁' a = col).card +
                (Finset.univ.filter fun a : Fin 6 => c₂' a = col).card := by
              have h1 : (Finset.univ.filter fun x : {w : SUVert q cs2 // w ∈ S} => c₁ x = col) =
                  (Finset.univ.filter fun a : Fin 6 => c₁' a = col).map emb0 ∪
                  (Finset.univ.filter fun a : Fin 6 => c₂' a = col).map emb1 := by
                ext ⟨w, hw⟩
                cases w with
                | inl _ => exact False.elim (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw)
                | inr p =>
                  rcases p with ⟨i, a⟩
                  have hlt : i.1 < 2 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw; exact hw
                  by_cases hi : i.1 = 0
                  · have hi0 : i = idx0 := Fin.ext hi
                    subst hi0
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                      Finset.mem_map]
                    dsimp only [c₁]; rw [dif_pos (rfl : idx0.1 = 0)]
                    constructor
                    · intro h; exact Or.inl ⟨a, h, rfl⟩
                    · rintro (⟨a', ha', heq⟩ | ⟨b', _, heq⟩)
                      · exact (emb0.injective heq) ▸ ha'
                      · have h' := congrArg Subtype.val heq
                        dsimp [emb1] at h'
                        injection h' with h''
                        have h01 : idx1.1 = idx0.1 := congrArg Fin.val (Sigma.mk.inj h'').1
                        change (1 : ℕ) = 0 at h01; omega
                  · have hi1 : i = idx1 := Fin.ext (by change i.1 = 1; omega)
                    subst hi1
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                      Finset.mem_map]
                    dsimp only [c₁]; rw [dif_neg hidx1_ne]
                    constructor
                    · intro h; exact Or.inr ⟨a, h, rfl⟩
                    · rintro (⟨a', _, heq⟩ | ⟨b', hb', heq⟩)
                      · have h' := congrArg Subtype.val heq
                        dsimp [emb0] at h'
                        injection h' with h''
                        have h01 : idx0.1 = idx1.1 := congrArg Fin.val (Sigma.mk.inj h'').1
                        change (0 : ℕ) = 1 at h01; omega
                      · exact (emb1.injective heq) ▸ hb'
              rw [h1, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
              rcases hx1 with ⟨a, _, rfl⟩
              rcases hx2 with ⟨b, _, h⟩
              have h' := congrArg Subtype.val h
              dsimp [emb0, emb1] at h'
              injection h' with h''
              have h10 : idx1.1 = idx0.1 := congrArg Fin.val (Sigma.mk.inj h'').1
              change (1 : ℕ) = 0 at h10; omega
            rw [hsplit]
            exact hcnt3 col

private lemma eq4_squareUnion :
    ∀ (N : ℕ) (q : ℕ) (cs : List ℕ),
      q + cs.sum = N →
      (∀ n ∈ cs, n = 6 ∨ 8 ≤ n) →
      Eq4Choosable (SUGraph q cs) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro q cs hN hcs
    classical
    by_cases hN4 : N ≤ 4
    · exact eq4_of_card_le_four (SUGraph q cs) (by rw [card_suVert, hN]; exact hN4)
    by_cases hq4 : 4 ≤ q
    · exact eq4_su_peel_path4 hq4 (ih (N - 4) (by omega) (q - 4) cs (by omega) hcs)
    by_cases hex8 : ∃ n ∈ cs, 8 ≤ n
    · obtain ⟨n, hn_mem, hn8⟩ := hex8
      let cs' := cs.erase n
      have hperm : (n :: cs').Perm cs := (List.perm_cons_erase hn_mem).symm
      have hsum' : q + (n - 8) + cs'.sum = N - 8 := by
        have hp := hperm.sum_eq
        simp only [List.sum_cons] at hp
        omega
      have hcs' : ∀ m ∈ cs', m = 6 ∨ 8 ≤ m := fun m hm =>
        hcs m (hperm.subset (List.mem_cons_of_mem n hm))
      exact eq4_su_perm hperm.symm
        (eq4_su_peel_cyc8 hn8 (ih (N - 8) (by omega) (q + (n - 8)) cs' hsum' hcs'))
    · push Not at hex8
      have hall6 : ∀ n ∈ cs, n = 6 := fun n hn => by
        rcases hcs n hn with h6 | h8
        · exact h6
        · exact absurd h8 (not_le.mpr (hex8 n hn))
      match cs with
      | [] => simp at hN; omega
      | [n₁] =>
        have hn1 : n₁ = 6 := hall6 n₁ (by simp)
        subst hn1
        exact eq4_su_single_cyc6 (by omega)
      | n₁ :: n₂ :: cs'' =>
        have hn1 : n₁ = 6 := hall6 n₁ (by simp)
        have hn2 : n₂ = 6 := hall6 n₂ (by simp)
        subst hn1; subst hn2
        have hsum'' : q + cs''.sum = N - 12 := by simp [List.sum_cons] at hN; omega
        have hcs'' : ∀ m ∈ cs'', m = 6 ∨ 8 ≤ m := fun m hm =>
          hcs m (List.mem_cons_of_mem 6 (List.mem_cons_of_mem 6 hm))
        exact eq4_su_peel_two_cyc6 (ih (N - 12) (by simp [List.sum_cons] at hN; omega) q cs'' hsum'' hcs'')

/-! ### Section 4: Path/cycle decomposition of `G` with `Δ(G) ≤ 2` into `SUGraph q cs` -/

private lemma grow_maximal_path {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S)
    (p : List V) (hpne : p ≠ []) (hpnd : p.Nodup) (hpS : ∀ v ∈ p, v ∈ S)
    (hpadj : ∀ i (hi : i + 1 < p.length), G.Adj (p[i]'(by omega)) p[i + 1]) :
    ∃ q : List V, ∃ hqne : q ≠ [],
      q.Nodup ∧ (∀ v ∈ q, v ∈ S) ∧
      q.head? = p.head? ∧
      (∀ i (hi : i + 1 < q.length), G.Adj (q[i]'(by omega)) q[i + 1]) ∧
      ∀ w, G.Adj (q.getLast hqne) w → w ∈ q := by
  classical
  -- Strong induction on `S.card - p.length`
  suffices ∀ k : ℕ, ∀ p : List V, S.card - p.length ≤ k →
      (hpne : p ≠ []) → p.Nodup → (∀ v ∈ p, v ∈ S) →
      (∀ i (hi : i + 1 < p.length), G.Adj (p[i]'(by omega)) p[i + 1]) →
      ∃ q : List V, ∃ hqne : q ≠ [],
        q.Nodup ∧ (∀ v ∈ q, v ∈ S) ∧ q.head? = p.head? ∧
        (∀ i (hi : i + 1 < q.length), G.Adj (q[i]'(by omega)) q[i + 1]) ∧
        ∀ w, G.Adj (q.getLast hqne) w → w ∈ q from
    this (S.card - p.length) p le_rfl hpne hpnd hpS hpadj
  intro k
  induction k with
  | zero =>
    intro p hk hpne hpnd hpS hpadj
    refine ⟨p, hpne, hpnd, hpS, rfl, hpadj, ?_⟩
    intro w hw
    by_contra hwn
    have hwS : w ∈ S := hclosed _ (hpS _ (List.getLast_mem hpne)) w hw
    have hsub : insert w p.toFinset ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, List.mem_toFinset] at hx
      rcases hx with rfl | hxp
      · exact hwS
      · exact hpS x hxp
    have hcard : p.length + 1 ≤ S.card := by
      have h1 : (insert w p.toFinset).card = p.toFinset.card + 1 :=
        Finset.card_insert_of_notMem (by simpa using hwn)
      rw [List.toFinset_card_of_nodup hpnd] at h1
      exact h1 ▸ Finset.card_le_card hsub
    omega
  | succ k ih =>
    intro p hk hpne hpnd hpS hpadj
    by_cases hext : ∃ w, G.Adj (p.getLast hpne) w ∧ w ∉ p
    · obtain ⟨w, hwAdj, hwn⟩ := hext
      let p' := p ++ [w]
      have hp'ne : p' ≠ [] := by simp [p']
      have hp'nd : p'.Nodup := by
        rw [List.nodup_append]
        exact ⟨hpnd, List.nodup_singleton w, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact fun h => hwn (h ▸ ha)⟩
      have hp'S : ∀ v ∈ p', v ∈ S := by
        intro v hv
        simp only [p', List.mem_append, List.mem_singleton] at hv
        rcases hv with hvp | rfl
        · exact hpS v hvp
        · exact hclosed _ (hpS _ (List.getLast_mem hpne)) v hwAdj
      have hp'len : p'.length = p.length + 1 := by simp [p']
      have hplenS : p.length ≤ S.card := by
        have hsub : p.toFinset ⊆ S := fun x hx => hpS x (List.mem_toFinset.mp hx)
        simpa [List.toFinset_card_of_nodup hpnd] using Finset.card_le_card hsub
      have hk' : S.card - p'.length ≤ k := by omega
      have hp'head : p'.head? = p.head? := by
        cases p with
        | nil => exact absurd rfl hpne
        | cons a l => rfl
      have hp'adj : ∀ i (hi : i + 1 < p'.length), G.Adj (p'[i]'(by omega)) p'[i + 1] := by
        intro i hi
        rw [hp'len] at hi
        by_cases hilt : i + 1 < p.length
        · have h1 : p'[i]'(by omega) = p[i]'(by omega) := List.getElem_append_left (by omega)
          have h2 : p'[i + 1]'(by omega) = p[i + 1]'hilt := List.getElem_append_left hilt
          rw [h1, h2]; exact hpadj i hilt
        · have hieq : i + 1 = p.length := by omega
          have h1 : p'[i]'(by omega) = p.getLast hpne := by
            rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
            congr 1; omega
          have h2 : p'[i + 1]'(by omega) = w := by
            have : i + 1 - p.length = 0 := by omega
            simp [p', List.getElem_append_right (show p.length ≤ i + 1 by omega), this]
          rw [h1, h2]; exact hwAdj
      obtain ⟨q, hqne, h1, h2, h3, h4, h5⟩ := ih p' hk' hp'ne hp'nd hp'S hp'adj
      exact ⟨q, hqne, h1, h2, h3.trans hp'head, h4, h5⟩
    · push Not at hext
      exact ⟨p, hpne, hpnd, hpS, rfl, hpadj, hext⟩

private lemma edge_endpoints {V : Type} {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ a b : V, e = s(a, b) ∧ G.Adj a b := by
  induction e using Sym2.ind with
  | h a b => exact ⟨a, b, rfl, he⟩

private lemma neighborFinset_eq_pair {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    G.neighborFinset v = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; exact (G.mem_neighborFinset v a).mpr ha
    · rw [hx]; exact (G.mem_neighborFinset v b).mpr hb
  have hcard : (G.neighborFinset v).card ≤ ({a, b} : Finset V).card := by
    rw [G.card_neighborFinset_eq_degree, Finset.card_pair hab]
    exact hdeg v
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma neighborFinset_eq_singleton {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a : V}
    (hdeg : G.degree v ≤ 1) (ha : G.Adj v a) :
    G.neighborFinset v = {a} := by
  have hsub : ({a} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx]; exact (G.mem_neighborFinset v a).mpr ha
  have hcard : (G.neighborFinset v).card ≤ ({a} : Finset V).card := by
    rw [G.card_neighborFinset_eq_degree, Finset.card_singleton]
    exact hdeg
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma totalGraph_adj_iff {V : Type} (G : SimpleGraph V) (x y : V ⊕ G.edgeSet) :
    (totalGraph G).Adj x y ↔
      x ≠ y ∧
      match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
      | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
      | Sum.inr e, Sum.inr f => ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) := by
  simp only [totalGraph, SimpleGraph.fromRel_adj]
  cases x <;> cases y <;> simp only [totalRel, or_false, false_or, ne_eq, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, not_false_eq_true, true_and]
  · constructor
    · rintro ⟨hne, h | h⟩; exact ⟨hne, h⟩; exact ⟨hne, h.symm⟩
    · rintro ⟨hne, h⟩; exact ⟨hne, Or.inl h⟩
  · constructor
    · rintro ⟨hne, h | ⟨v, hv1, hv2⟩⟩; exact ⟨hne, h⟩; exact ⟨hne, ⟨v, hv2, hv1⟩⟩
    · rintro ⟨hne, h⟩; exact ⟨hne, Or.inl h⟩

private noncomputable def split_closed_equiv {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S C : Finset V) (hCS : C ⊆ S) (hCcl : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) :
    ({v : V // v ∈ S} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ S}) ≃
    ({v : V // v ∈ C} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C}) ⊕
    ({v : V // v ∈ S \ C} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ S \ C}) := by
  classical
  have hCcl_symm : ∀ (e : G.edgeSet), (∃ v ∈ (e : Sym2 V), v ∈ C) → ∀ v ∈ (e : Sym2 V), v ∈ C := by
    intro ⟨e, he⟩ ⟨u, hu, huC⟩ v hv
    obtain ⟨a, b, rfl, hab⟩ := edge_endpoints he
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · rw [hv, ← hu]; exact huC
    · rw [hv]; exact hCcl a (hu ▸ huC) b hab
    · rw [hv]; exact hCcl b (hu ▸ huC) a hab.symm
    · rw [hv, ← hu]; exact huC
  have hSdiff_e : ∀ (e : G.edgeSet), (∀ v ∈ (e : Sym2 V), v ∈ S) →
      ¬ (∀ v ∈ (e : Sym2 V), v ∈ C) → ∀ v ∈ (e : Sym2 V), v ∈ S \ C := by
    intro e heS hnot v hv
    exact Finset.mem_sdiff.mpr ⟨heS v hv, fun hvC => hnot (hCcl_symm e ⟨v, hv, hvC⟩)⟩
  exact
    { toFun := fun x =>
        match x with
        | Sum.inl ⟨v, hv⟩ =>
          if hvC : v ∈ C then Sum.inl (Sum.inl ⟨v, hvC⟩)
          else Sum.inr (Sum.inl ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvC⟩⟩)
        | Sum.inr ⟨e, heS⟩ =>
          if heC : ∀ v ∈ (e : Sym2 V), v ∈ C then Sum.inl (Sum.inr ⟨e, heC⟩)
          else Sum.inr (Sum.inr ⟨e, hSdiff_e e heS heC⟩)
      invFun := fun y =>
        match y with
        | Sum.inl (Sum.inl ⟨v, hvC⟩) => Sum.inl ⟨v, hCS hvC⟩
        | Sum.inl (Sum.inr ⟨e, heC⟩) => Sum.inr ⟨e, fun v hv => hCS (heC v hv)⟩
        | Sum.inr (Sum.inl ⟨v, hvD⟩) => Sum.inl ⟨v, (Finset.mem_sdiff.mp hvD).1⟩
        | Sum.inr (Sum.inr ⟨e, heD⟩) => Sum.inr ⟨e, fun v hv => (Finset.mem_sdiff.mp (heD v hv)).1⟩
      left_inv := fun x => by
        rcases x with ⟨v, hv⟩ | ⟨e, heS⟩
        · by_cases hvC : v ∈ C
          · dsimp only; rw [dif_pos hvC]
          · dsimp only; rw [dif_neg hvC]
        · by_cases heC : ∀ v ∈ (e : Sym2 V), v ∈ C
          · dsimp only; rw [dif_pos heC]
          · dsimp only; rw [dif_neg heC]
      right_inv := fun y => by
        rcases y with (⟨v, hvC⟩ | ⟨e, heC⟩) | (⟨v, hvD⟩ | ⟨e, heD⟩)
        · dsimp only; rw [dif_pos hvC]
        · dsimp only; rw [dif_pos heC]
        · have hnot : v ∉ C := (Finset.mem_sdiff.mp hvD).2
          dsimp only; rw [dif_neg hnot]
        · have hnot : ¬ ∀ v ∈ (e : Sym2 V), v ∈ C := by
            intro hall
            obtain ⟨a, b, hab, _⟩ := edge_endpoints e.2
            have ha : a ∈ (e : Sym2 V) := by rw [hab]; exact Sym2.mem_mk_left a b
            exact (Finset.mem_sdiff.mp (heD a ha)).2 (hall a ha)
          dsimp only; rw [dif_neg hnot] }

private lemma split_closed_val {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S C : Finset V) (hCS : C ⊆ S) (hCcl : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C)
    (z : {v : V // v ∈ S} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ S}) :
    Sum.map Subtype.val Subtype.val z =
      match split_closed_equiv G S C hCS hCcl z with
      | Sum.inl x₁ => Sum.map Subtype.val Subtype.val x₁
      | Sum.inr x₂ => Sum.map Subtype.val Subtype.val x₂ := by
  classical
  rcases z with ⟨v, hv⟩ | ⟨e, he⟩
  · by_cases hvC : v ∈ C
    · dsimp only [split_closed_equiv, Equiv.coe_fn_mk]; rw [dif_pos hvC]; rfl
    · dsimp only [split_closed_equiv, Equiv.coe_fn_mk]; rw [dif_neg hvC]; rfl
  · by_cases heC : ∀ v ∈ (e : Sym2 V), v ∈ C
    · dsimp only [split_closed_equiv, Equiv.coe_fn_mk]; rw [dif_pos heC]; rfl
    · dsimp only [split_closed_equiv, Equiv.coe_fn_mk]; rw [dif_neg heC]; rfl

private lemma no_cross_closed {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S C : Finset V) (hCcl : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C)
    (x₁ : {v : V // v ∈ C} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C})
    (x₂ : {v : V // v ∈ S \ C} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ S \ C}) :
    ¬ (totalGraph G).Adj (Sum.map Subtype.val Subtype.val x₁)
      (Sum.map Subtype.val Subtype.val x₂) := by
  intro hadj
  rw [totalGraph_adj_iff] at hadj
  rcases hadj with ⟨_, hrel⟩
  cases x₁ with
  | inl u =>
    cases x₂ with
    | inl v => exact (Finset.mem_sdiff.mp v.2).2 (hCcl u.1 u.2 v.1 hrel)
    | inr e => exact (Finset.mem_sdiff.mp (e.2 u.1 hrel)).2 u.2
  | inr e =>
    cases x₂ with
    | inl v => exact (Finset.mem_sdiff.mp v.2).2 (e.2 v.1 hrel)
    | inr f =>
      obtain ⟨w, hwe, hwf⟩ := hrel
      exact (Finset.mem_sdiff.mp (f.2 w hwf)).2 (e.2 w hwe)

private lemma decompose_path_comp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2)
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S)
    (v₀ : V) (hv₀S : v₀ ∈ S) (hv₀deg : G.degree v₀ ≤ 1) :
    ∃ (C : Finset V) (t : ℕ),
      C ⊆ S ∧ 0 < C.card ∧ (∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) ∧ 1 ≤ t ∧
      ∃ ψ : ({v : V // v ∈ C} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C}) ≃ Fin (2 * t - 1),
        ∀ x y,
          (totalGraph G).Adj (Sum.map Subtype.val Subtype.val x)
            (Sum.map Subtype.val Subtype.val y) →
          (PathSq (2 * t - 1)).Adj (ψ x) (ψ y) := by
  classical
  obtain ⟨p, hpne, hpnd, hpS, hphead, hpadj, hpmax⟩ :=
    grow_maximal_path G S hclosed [v₀] (by simp) (List.nodup_singleton v₀)
      (by intro v hv; simp at hv; subst hv; exact hv₀S) (by intro i hi; simp at hi)
  set t := p.length with ht_def
  have ht1 : 1 ≤ t := List.length_pos_of_ne_nil hpne
  have hp0 : p[0]'(by omega) = v₀ := by
    cases p with
    | nil => exact absurd rfl hpne
    | cons a l => simp at hphead; exact hphead
  have hint : ∀ (i : ℕ) (hi1 : 0 < i) (hi2 : i + 1 < t),
      G.neighborFinset (p[i]'(by omega)) = {p[i - 1]'(by omega), p[i + 1]'hi2} := by
    intro i hi1 hi2
    have h1 : G.Adj (p[i]'(by omega)) (p[i - 1]'(by omega)) := by
      have := hpadj (i - 1) (by omega)
      have heq : i - 1 + 1 = i := by omega
      simpa [heq] using this.symm
    have h2 : G.Adj (p[i]'(by omega)) (p[i + 1]'hi2) := hpadj i hi2
    have hne : (p[i - 1]'(by omega)) ≠ p[i + 1]'hi2 := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hpnd).mp heq
      omega
    exact neighborFinset_eq_pair G hdeg h1 h2 hne
  have hp_closed : ∀ u ∈ p.toFinset, ∀ w, G.Adj u w → w ∈ p.toFinset := by
    intro u hu w huw
    rw [List.mem_toFinset] at hu ⊢
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    by_cases hi0 : i = 0
    · subst hi0
      rw [hp0] at huw
      by_cases ht2 : 2 ≤ t
      · have h01 : G.Adj v₀ (p[1]'(by omega)) := by simpa [hp0] using hpadj 0 (by omega)
        have hnb := neighborFinset_eq_singleton G hv₀deg h01
        have hw1 : w ∈ ({p[1]'(by omega)} : Finset V) :=
          hnb ▸ (G.mem_neighborFinset v₀ w).mpr huw
        rw [Finset.mem_singleton] at hw1; subst hw1
        exact List.getElem_mem (by omega)
      · have hlast : p.getLast hpne = v₀ := by
          rw [List.getLast_eq_getElem]; convert hp0; omega
        exact hpmax w (hlast ▸ huw)
    · by_cases hilast : i + 1 = t
      · have hlast : p.getLast hpne = p[i]'hi := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        exact hpmax w (hlast ▸ huw)
      · have hnb := hint i (by omega) (by omega)
        have hwmem : w ∈ ({p[i - 1]'(by omega), p[i + 1]'(by omega)} : Finset V) :=
          hnb ▸ (G.mem_neighborFinset _ w).mpr huw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
        rcases hwmem with rfl | rfl <;> exact List.getElem_mem _
  have hpadj_iff : ∀ (i j : Fin t), G.Adj p[i] p[j] ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j
    constructor
    · intro hadj
      by_cases hi0 : i.1 = 0
      · have hpi : p[i] = v₀ := by rw [← hp0]; simp only [Fin.getElem_fin, hi0]
        by_cases ht2 : 2 ≤ t
        · have h01 : G.Adj v₀ (p[1]'(by omega)) := by simpa [hp0] using hpadj 0 (by omega)
          have hnb := neighborFinset_eq_singleton G hv₀deg h01
          have hjmem : p[j] ∈ ({p[1]'(by omega)} : Finset V) :=
            hnb ▸ (G.mem_neighborFinset v₀ p[j]).mpr (hpi ▸ hadj)
          rw [Finset.mem_singleton] at hjmem
          have hj1 : j.1 = 1 := (List.Nodup.getElem_inj_iff hpnd).mp hjmem
          omega
        · have : i = j := Fin.ext (by omega)
          exact False.elim ((this ▸ hadj).ne rfl)
      · by_cases hilast : i.1 + 1 < t
        · have hnb := hint i.1 (by omega) hilast
          have hjmem : p[j] ∈ ({p[i.1 - 1]'(by omega), p[i.1 + 1]'hilast} : Finset V) :=
            hnb ▸ (G.mem_neighborFinset _ p[j]).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
          rcases hjmem with h1 | h2
          · have := (List.Nodup.getElem_inj_iff hpnd).mp h1; omega
          · have := (List.Nodup.getElem_inj_iff hpnd).mp h2; omega
        · have hji := hadj.symm
          by_cases hj0 : j.1 = 0
          · have hpj : p[j] = v₀ := by rw [← hp0]; simp only [Fin.getElem_fin, hj0]
            have ht2 : 2 ≤ t := by have := G.ne_of_adj hadj; omega
            have h01 : G.Adj v₀ (p[1]'(by omega)) := by simpa [hp0] using hpadj 0 (by omega)
            have hnb := neighborFinset_eq_singleton G hv₀deg h01
            have himem : p[i] ∈ ({p[1]'(by omega)} : Finset V) :=
              hnb ▸ (G.mem_neighborFinset v₀ p[i]).mpr (hpj ▸ hji)
            rw [Finset.mem_singleton] at himem
            have hi1 : i.1 = 1 := (List.Nodup.getElem_inj_iff hpnd).mp himem
            omega
          · by_cases hjlast : j.1 + 1 < t
            · have hnb := hint j.1 (by omega) hjlast
              have himem : p[i] ∈ ({p[j.1 - 1]'(by omega), p[j.1 + 1]'hjlast} : Finset V) :=
                hnb ▸ (G.mem_neighborFinset _ p[i]).mpr hji
              simp only [Finset.mem_insert, Finset.mem_singleton] at himem
              rcases himem with h1 | h2
              · have := (List.Nodup.getElem_inj_iff hpnd).mp h1; omega
              · have := (List.Nodup.getElem_inj_iff hpnd).mp h2; omega
            · have : i = j := Fin.ext (by omega)
              exact False.elim ((this ▸ hadj).ne rfl)
    · rintro (h | h)
      · have hi' : i.1 + 1 < t := by omega
        have hj' : (⟨i.1 + 1, hi'⟩ : Fin t) = j := Fin.ext h
        simpa [← hj'] using hpadj i.1 hi'
      · have hj' : j.1 + 1 < t := by omega
        have hi' : (⟨j.1 + 1, hj'⟩ : Fin t) = i := Fin.ext h
        simpa [← hi'] using (hpadj j.1 hj').symm
  let C := p.toFinset
  have hCS : C ⊆ S := fun x hx => hpS x (List.mem_toFinset.mp hx)
  have hCpos : 0 < C.card := by rw [List.toFinset_card_of_nodup hpnd]; omega
  let vIdx (v : {x : V // x ∈ C}) : Fin t :=
    ⟨p.idxOf v.1, List.idxOf_lt_length_of_mem (List.mem_toFinset.mp v.2)⟩
  have hvIdx_get : ∀ v : {x : V // x ∈ C}, p[vIdx v] = v.1 := fun v =>
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp v.2))
  have hvIdx_of : ∀ i : Fin t, vIdx ⟨p[i], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩ = i :=
    fun i => Fin.ext ((List.Nodup.getElem_inj_iff hpnd).mp (hvIdx_get _))
  have hedge_ex : ∀ e : {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C},
      ∃ i : Fin (t - 1), (e.1 : Sym2 V) = s(p[i.1]'(by omega), p[i.1 + 1]'(by omega)) := by
    intro ⟨⟨e, he⟩, heC⟩
    obtain ⟨a, b, rfl, hab⟩ := edge_endpoints he
    have haC : a ∈ C := heC a (Sym2.mem_mk_left a b)
    have hbC : b ∈ C := heC b (Sym2.mem_mk_right a b)
    let ia := vIdx ⟨a, haC⟩
    let ib := vIdx ⟨b, hbC⟩
    have hadj' : G.Adj p[ia] p[ib] := by rwa [hvIdx_get, hvIdx_get]
    rcases (hpadj_iff ia ib).mp hadj' with h1 | h2
    · refine ⟨⟨ia.1, by omega⟩, ?_⟩
      have h1' : p[ia.1]'(by omega) = a := hvIdx_get ⟨a, haC⟩
      have h2' : p[ia.1 + 1]'(by omega) = b := by
        have hEq : p[ia.1 + 1]'(by omega) = p[ib] := by simp only [Fin.getElem_fin, h1]
        rw [hEq]; exact hvIdx_get ⟨b, hbC⟩
      change s(a, b) = s(p[ia.1]'(by omega), p[ia.1 + 1]'(by omega))
      rw [h1', h2']
    · refine ⟨⟨ib.1, by omega⟩, ?_⟩
      have h1' : p[ib.1]'(by omega) = b := hvIdx_get ⟨b, hbC⟩
      have h2' : p[ib.1 + 1]'(by omega) = a := by
        have hEq : p[ib.1 + 1]'(by omega) = p[ia] := by simp only [Fin.getElem_fin, h2]
        rw [hEq]; exact hvIdx_get ⟨a, haC⟩
      change s(a, b) = s(p[ib.1]'(by omega), p[ib.1 + 1]'(by omega))
      rw [h1', h2', Sym2.eq_swap]
  have hedge_uniq : ∀ (i j : Fin (t - 1)),
      s(p[i.1]'(by omega), p[i.1 + 1]'(by omega)) =
      s(p[j.1]'(by omega), p[j.1 + 1]'(by omega)) → i = j := by
    intro i j heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hpnd).mp h1)
    · have e1 := (List.Nodup.getElem_inj_iff hpnd).mp h1
      have e2 := (List.Nodup.getElem_inj_iff hpnd).mp h2
      omega
  let eIdx (e : {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C}) : Fin (t - 1) :=
    (hedge_ex e).choose
  have heIdx_spec : ∀ e, (e.1 : Sym2 V) =
      s(p[(eIdx e).1]'(by omega), p[(eIdx e).1 + 1]'(by omega)) :=
    fun e => (hedge_ex e).choose_spec
  let mkEdge (i : Fin (t - 1)) : {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C} :=
    ⟨⟨s(p[i.1]'(by omega), p[i.1 + 1]'(by omega)), hpadj i.1 (by omega)⟩,
      fun v hv => by
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
  let ψ : ({v : V // v ∈ C} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C}) ≃ Fin (2 * t - 1) :=
    { toFun := fun x =>
        match x with
        | Sum.inl v => ⟨2 * (vIdx v).1, by omega⟩
        | Sum.inr e => ⟨2 * (eIdx e).1 + 1, by omega⟩
      invFun := fun a =>
        if h : a.1 % 2 = 0 then
          Sum.inl ⟨p[a.1 / 2]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
        else
          Sum.inr (mkEdge ⟨a.1 / 2, by omega⟩)
      left_inv := fun x => by
        rcases x with v | e
        · simp only [Nat.mul_mod_right, ↓reduceDIte]
          apply congrArg Sum.inl; apply Subtype.ext
          have : 2 * (vIdx v).1 / 2 = (vIdx v).1 := by omega
          simpa [this] using hvIdx_get v
        · have hodd : (2 * (eIdx e).1 + 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceDIte]
          apply congrArg Sum.inr; apply Subtype.ext; apply Subtype.ext
          have : (2 * (eIdx e).1 + 1) / 2 = (eIdx e).1 := by omega
          simpa [mkEdge, this] using (heIdx_spec e).symm
      right_inv := fun a => by
        by_cases h : a.1 % 2 = 0
        · simp only [h, ↓reduceDIte]
          apply Fin.ext
          have hv := hvIdx_of ⟨a.1 / 2, by omega⟩
          have hval : (vIdx ⟨p[a.1 / 2]'(by omega), _⟩).1 = a.1 / 2 := congrArg Fin.val hv
          dsimp; omega
        · simp only [h, ↓reduceDIte]
          apply Fin.ext
          have he : eIdx (mkEdge ⟨a.1 / 2, by omega⟩) = ⟨a.1 / 2, by omega⟩ :=
            hedge_uniq _ _ (heIdx_spec (mkEdge ⟨a.1 / 2, by omega⟩)).symm
          have hval : (eIdx (mkEdge ⟨a.1 / 2, by omega⟩)).1 = a.1 / 2 := congrArg Fin.val he
          dsimp; omega }
  refine ⟨C, t, hCS, hCpos, hp_closed, ht1, ψ, ?_⟩
  intro x y hxy
  rw [totalGraph_adj_iff] at hxy
  rcases hxy with ⟨hne, hrel⟩
  have hdist : (ψ x).1 ≤ (ψ y).1 + 2 ∧ (ψ y).1 ≤ (ψ x).1 + 2 := by
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        have hadj : G.Adj p[vIdx u] p[vIdx v] := by simpa [hvIdx_get] using hrel
        dsimp only [ψ, Equiv.coe_fn_mk]
        rcases (hpadj_iff (vIdx u) (vIdx v)).mp hadj with h1 | h2 <;> omega
      | inr e =>
        have hmem : p[vIdx u] ∈ s(p[(eIdx e).1]'(by omega), p[(eIdx e).1 + 1]'(by omega)) := by
          simpa [hvIdx_get, heIdx_spec] using hrel
        simp only [Sym2.mem_iff] at hmem
        dsimp only [ψ, Equiv.coe_fn_mk]
        rcases hmem with h1 | h2
        · have := (List.Nodup.getElem_inj_iff hpnd).mp h1; omega
        · have := (List.Nodup.getElem_inj_iff hpnd).mp h2; omega
    | inr e =>
      cases y with
      | inl v =>
        have hmem : p[vIdx v] ∈ s(p[(eIdx e).1]'(by omega), p[(eIdx e).1 + 1]'(by omega)) := by
          simpa [hvIdx_get, heIdx_spec] using hrel
        simp only [Sym2.mem_iff] at hmem
        dsimp only [ψ, Equiv.coe_fn_mk]
        rcases hmem with h1 | h2
        · have := (List.Nodup.getElem_inj_iff hpnd).mp h1; omega
        · have := (List.Nodup.getElem_inj_iff hpnd).mp h2; omega
      | inr f =>
        obtain ⟨w, hwe, hwf⟩ := hrel
        rw [heIdx_spec e] at hwe; rw [heIdx_spec f] at hwf
        simp only [Sym2.mem_iff] at hwe hwf
        dsimp only [ψ, Equiv.coe_fn_mk]
        rcases hwe with rfl | rfl <;> rcases hwf with h1 | h2
        · have := (List.Nodup.getElem_inj_iff hpnd).mp h1; omega
        · have := (List.Nodup.getElem_inj_iff hpnd).mp h2; omega
        · have := (List.Nodup.getElem_inj_iff hpnd).mp h1; omega
        · have := (List.Nodup.getElem_inj_iff hpnd).mp h2; omega
  exact ⟨fun h => hne (by have h' := ψ.injective h; subst h'; rfl), hdist.1, hdist.2⟩

private lemma decompose_cycle_comp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2)
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S)
    (hdeg2 : ∀ v ∈ S, G.degree v = 2)
    (v₀ : V) (hv₀S : v₀ ∈ S) :
    ∃ (C : Finset V) (t : ℕ),
      C ⊆ S ∧ 0 < C.card ∧ (∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) ∧ 3 ≤ t ∧
      ∃ ψ : ({v : V // v ∈ C} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C}) ≃ Fin (2 * t),
        ∀ x y,
          (totalGraph G).Adj (Sum.map Subtype.val Subtype.val x)
            (Sum.map Subtype.val Subtype.val y) →
          (CycSq (2 * t)).Adj (ψ x) (ψ y) := by
  classical
  obtain ⟨p, hpne, hpnd, hpS, hphead, hpadj, hpmax⟩ :=
    grow_maximal_path G S hclosed [v₀] (by simp) (List.nodup_singleton v₀)
      (by intro v hv; simp at hv; subst hv; exact hv₀S) (by intro i hi; simp at hi)
  set t := p.length with ht_def
  have ht1 : 1 ≤ t := List.length_pos_of_ne_nil hpne
  have ht3 : 3 ≤ t := by
    by_contra hlt
    have hlast_deg : G.degree (p.getLast hpne) = 2 := hdeg2 _ (hpS _ (List.getLast_mem hpne))
    have hsub : G.neighborFinset (p.getLast hpne) ⊆ p.toFinset.erase (p.getLast hpne) := by
      intro w hw
      have hadj := (G.mem_neighborFinset _ w).mp hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, List.mem_toFinset.mpr (hpmax w hadj)⟩
    have hcard : 2 ≤ t - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, hlast_deg,
          Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.getLast_mem hpne)),
          List.toFinset_card_of_nodup hpnd] at h1
      exact h1
    omega
  have hint : ∀ (i : ℕ) (hi1 : 0 < i) (hi2 : i + 1 < t),
      G.neighborFinset (p[i]'(by omega)) = {p[i - 1]'(by omega), p[i + 1]'hi2} := by
    intro i hi1 hi2
    have h1 : G.Adj (p[i]'(by omega)) (p[i - 1]'(by omega)) := by
      have := hpadj (i - 1) (by omega)
      have heq : i - 1 + 1 = i := by omega
      simpa [heq] using this.symm
    have h2 : G.Adj (p[i]'(by omega)) (p[i + 1]'hi2) := hpadj i hi2
    have hne : (p[i - 1]'(by omega)) ≠ p[i + 1]'hi2 := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hpnd).mp heq
      omega
    exact neighborFinset_eq_pair G hdeg h1 h2 hne
  have hclose : G.Adj (p[t - 1]'(by omega)) (p[0]'(by omega)) := by
    have hlast_eq : p.getLast hpne = p[t - 1]'(by omega) := List.getLast_eq_getElem hpne
    have hdeg_last : (G.neighborFinset (p[t - 1]'(by omega))).card = 2 := by
      rw [G.card_neighborFinset_eq_degree]
      exact hdeg2 _ (hpS _ (List.getElem_mem _))
    have hprev : p[t - 2]'(by omega) ∈ G.neighborFinset (p[t - 1]'(by omega)) := by
      rw [G.mem_neighborFinset]
      have := hpadj (t - 2) (by omega)
      have heq : t - 2 + 1 = t - 1 := by omega
      simpa [heq] using this.symm
    have hne_rem : ((G.neighborFinset (p[t - 1]'(by omega))).erase (p[t - 2]'(by omega))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hprev, hdeg_last]; omega
    obtain ⟨w, hw⟩ := hne_rem
    obtain ⟨hw_ne, hw_nb⟩ := Finset.mem_erase.mp hw
    have hwadj : G.Adj (p[t - 1]'(by omega)) w := (G.mem_neighborFinset _ w).mp hw_nb
    have hwp : w ∈ p := hpmax w (hlast_eq.symm ▸ hwadj)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwp
    by_cases hj0 : j = 0
    · subst hj0; exact hwadj
    · by_cases hjlast : j + 1 = t
      · have : p[j]'hj = p[t - 1]'(by omega) := by congr 1; omega
        exact False.elim ((this ▸ hwadj).ne rfl)
      · have hnb := hint j (by omega) (by omega)
        have hmem : p[t - 1]'(by omega) ∈ ({p[j - 1]'(by omega), p[j + 1]'(by omega)} : Finset V) :=
          hnb ▸ (G.mem_neighborFinset _ _).mpr hwadj.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · have := (List.Nodup.getElem_inj_iff hpnd).mp h1; omega
        · have := (List.Nodup.getElem_inj_iff hpnd).mp h2
          have hj2 : j = t - 2 := by omega
          subst hj2
          exact False.elim (hw_ne rfl)
  have hnb0 : G.neighborFinset (p[0]'(by omega)) = {p[1]'(by omega), p[t - 1]'(by omega)} := by
    have hne : (p[1]'(by omega)) ≠ p[t - 1]'(by omega) := by
      intro h; have := (List.Nodup.getElem_inj_iff hpnd).mp h; omega
    exact neighborFinset_eq_pair G hdeg (hpadj 0 (by omega)) hclose.symm hne
  have hnblast : G.neighborFinset (p[t - 1]'(by omega)) = {p[t - 2]'(by omega), p[0]'(by omega)} := by
    have h1 : G.Adj (p[t - 1]'(by omega)) (p[t - 2]'(by omega)) := by
      have := hpadj (t - 2) (by omega)
      have heq : t - 2 + 1 = t - 1 := by omega
      simpa [heq] using this.symm
    have hne : (p[t - 2]'(by omega)) ≠ p[0]'(by omega) := by
      intro h; have := (List.Nodup.getElem_inj_iff hpnd).mp h; omega
    exact neighborFinset_eq_pair G hdeg h1 hclose hne
  have hp_closed : ∀ u ∈ p.toFinset, ∀ w, G.Adj u w → w ∈ p.toFinset := by
    intro u hu w huw
    rw [List.mem_toFinset] at hu ⊢
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    by_cases hi0 : i = 0
    · subst hi0
      have hmem : w ∈ ({p[1]'(by omega), p[t - 1]'(by omega)} : Finset V) :=
        hnb0 ▸ (G.mem_neighborFinset _ w).mpr huw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> exact List.getElem_mem _
    · by_cases hilast : i + 1 = t
      · have hi' : i = t - 1 := by omega
        subst hi'
        have hmem : w ∈ ({p[t - 2]'(by omega), p[0]'(by omega)} : Finset V) :=
          hnblast ▸ (G.mem_neighborFinset _ w).mpr huw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> exact List.getElem_mem _
      · have hmem : w ∈ ({p[i - 1]'(by omega), p[i + 1]'(by omega)} : Finset V) :=
          hint i (by omega) (by omega) ▸ (G.mem_neighborFinset _ w).mpr huw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> exact List.getElem_mem _
  have hpadj_cyc : ∀ i : Fin t, G.Adj p[i] (p[(i.1 + 1) % t]'(Nat.mod_lt _ (by omega))) := by
    intro i
    by_cases hilast : i.1 + 1 < t
    · have hmod : (i.1 + 1) % t = i.1 + 1 := Nat.mod_eq_of_lt hilast
      simp only [Fin.getElem_fin, hmod]; exact hpadj i.1 hilast
    · have hi : i.1 = t - 1 := by omega
      have hmod : (i.1 + 1) % t = 0 := by rw [show i.1 + 1 = t by omega, Nat.mod_self]
      simp only [Fin.getElem_fin]
      simp only [hmod]
      simp only [hi]
      exact hclose
  have hpadj_iff : ∀ (i j : Fin t), G.Adj p[i] p[j] ↔
      (i.1 + 1) % t = j.1 ∨ (j.1 + 1) % t = i.1 := by
    intro i j
    constructor
    · intro hadj
      by_cases hi0 : i.1 = 0
      · have hpi : p[i] = p[0]'(by omega) := by simp only [Fin.getElem_fin, hi0]
        have hmem : p[j] ∈ ({p[1]'(by omega), p[t - 1]'(by omega)} : Finset V) :=
          hnb0 ▸ (G.mem_neighborFinset _ _).mpr (hpi ▸ hadj)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · have hj1 := (List.Nodup.getElem_inj_iff hpnd).mp h1
          left; rw [hi0, hj1]; exact Nat.mod_eq_of_lt (by omega)
        · have hjt := (List.Nodup.getElem_inj_iff hpnd).mp h2
          right; rw [hjt, hi0, show t - 1 + 1 = t by omega, Nat.mod_self]
      · by_cases hilast : i.1 + 1 = t
        · have hi' : i.1 = t - 1 := by omega
          have hpi : p[i] = p[t - 1]'(by omega) := by simp only [Fin.getElem_fin, hi']
          have hmem : p[j] ∈ ({p[t - 2]'(by omega), p[0]'(by omega)} : Finset V) :=
            hnblast ▸ (G.mem_neighborFinset _ _).mpr (hpi ▸ hadj)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · have hj2 := (List.Nodup.getElem_inj_iff hpnd).mp h1
            right; rw [hj2, show t - 2 + 1 = t - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
          · have hj0 := (List.Nodup.getElem_inj_iff hpnd).mp h2
            left; rw [hilast, Nat.mod_self, hj0]
        · have hmem : p[j] ∈ ({p[i.1 - 1]'(by omega), p[i.1 + 1]'(by omega)} : Finset V) :=
            hint i.1 (by omega) (by omega) ▸ (G.mem_neighborFinset _ _).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · have hj1 := (List.Nodup.getElem_inj_iff hpnd).mp h1
            right; rw [hj1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.isLt]
          · have hj2 := (List.Nodup.getElem_inj_iff hpnd).mp h2
            left; rw [Nat.mod_eq_of_lt (by omega), hj2]
    · rintro (h | h)
      · have hj : (⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = j := Fin.ext h
        simpa [← hj] using hpadj_cyc i
      · have hi : (⟨(j.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = i := Fin.ext h
        simpa [← hi] using (hpadj_cyc j).symm
  let C := p.toFinset
  have hCS : C ⊆ S := fun x hx => hpS x (List.mem_toFinset.mp hx)
  have hCpos : 0 < C.card := by rw [List.toFinset_card_of_nodup hpnd]; omega
  let vIdx (v : {x : V // x ∈ C}) : Fin t :=
    ⟨p.idxOf v.1, List.idxOf_lt_length_of_mem (List.mem_toFinset.mp v.2)⟩
  have hvIdx_get : ∀ v : {x : V // x ∈ C}, p[vIdx v] = v.1 := fun v =>
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp v.2))
  have hvIdx_of : ∀ i : Fin t, vIdx ⟨p[i], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩ = i :=
    fun i => Fin.ext ((List.Nodup.getElem_inj_iff hpnd).mp (hvIdx_get _))
  have hedge_ex : ∀ e : {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C},
      ∃ i : Fin t, (e.1 : Sym2 V) = s(p[i], p[(i.1 + 1) % t]'(Nat.mod_lt _ (by omega))) := by
    intro ⟨⟨e, he⟩, heC⟩
    obtain ⟨a, b, rfl, hab⟩ := edge_endpoints he
    have haC : a ∈ C := heC a (Sym2.mem_mk_left a b)
    have hbC : b ∈ C := heC b (Sym2.mem_mk_right a b)
    let ia := vIdx ⟨a, haC⟩
    let ib := vIdx ⟨b, hbC⟩
    have hadj' : G.Adj p[ia] p[ib] := by rwa [hvIdx_get, hvIdx_get]
    rcases (hpadj_iff ia ib).mp hadj' with h1 | h2
    · refine ⟨ia, ?_⟩
      have h1' : p[ia] = a := hvIdx_get ⟨a, haC⟩
      have h2' : p[(ia.1 + 1) % t]'(Nat.mod_lt _ (by omega)) = b := by
        have hEq : p[(ia.1 + 1) % t]'(Nat.mod_lt _ (by omega)) = p[ib] := by
          simp only [Fin.getElem_fin, h1]
        rw [hEq]; exact hvIdx_get ⟨b, hbC⟩
      change s(a, b) = s(p[ia], p[(ia.1 + 1) % t]'(Nat.mod_lt _ (by omega)))
      rw [h1', h2']
    · refine ⟨ib, ?_⟩
      have h1' : p[ib] = b := hvIdx_get ⟨b, hbC⟩
      have h2' : p[(ib.1 + 1) % t]'(Nat.mod_lt _ (by omega)) = a := by
        have hEq : p[(ib.1 + 1) % t]'(Nat.mod_lt _ (by omega)) = p[ia] := by
          simp only [Fin.getElem_fin, h2]
        rw [hEq]; exact hvIdx_get ⟨a, haC⟩
      change s(a, b) = s(p[ib], p[(ib.1 + 1) % t]'(Nat.mod_lt _ (by omega)))
      rw [h1', h2', Sym2.eq_swap]
  have hedge_uniq : ∀ (i j : Fin t),
      s(p[i], p[(i.1 + 1) % t]'(Nat.mod_lt _ (by omega))) =
      s(p[j], p[(j.1 + 1) % t]'(Nat.mod_lt _ (by omega))) → i = j := by
    intro i j heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hpnd).mp h1)
    · have e1 := (List.Nodup.getElem_inj_iff hpnd).mp h1
      have e2 := (List.Nodup.getElem_inj_iff hpnd).mp h2
      have hi := i.isLt; have hj := j.isLt
      by_cases hi1 : i.1 + 1 < t <;> by_cases hj1 : j.1 + 1 < t
      · rw [Nat.mod_eq_of_lt hi1] at e2; rw [Nat.mod_eq_of_lt hj1] at e1; omega
      · rw [Nat.mod_eq_of_lt hi1] at e2
        rw [show j.1 + 1 = t by omega, Nat.mod_self] at e1; omega
      · rw [show i.1 + 1 = t by omega, Nat.mod_self] at e2
        rw [Nat.mod_eq_of_lt hj1] at e1; omega
      · rw [show i.1 + 1 = t by omega, Nat.mod_self] at e2
        rw [show j.1 + 1 = t by omega, Nat.mod_self] at e1; omega
  let eIdx (e : {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C}) : Fin t :=
    (hedge_ex e).choose
  have heIdx_spec : ∀ e, (e.1 : Sym2 V) =
      s(p[eIdx e], p[((eIdx e).1 + 1) % t]'(Nat.mod_lt _ (by omega))) :=
    fun e => (hedge_ex e).choose_spec
  let mkEdge (i : Fin t) : {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C} :=
    ⟨⟨s(p[i], p[(i.1 + 1) % t]'(Nat.mod_lt _ (by omega))), hpadj_cyc i⟩,
      fun v hv => by
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
  let ψ : ({v : V // v ∈ C} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ C}) ≃ Fin (2 * t) :=
    { toFun := fun x =>
        match x with
        | Sum.inl v => ⟨2 * (vIdx v).1, by omega⟩
        | Sum.inr e => ⟨2 * (eIdx e).1 + 1, by omega⟩
      invFun := fun a =>
        if h : a.1 % 2 = 0 then
          Sum.inl ⟨p[a.1 / 2]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
        else
          Sum.inr (mkEdge ⟨a.1 / 2, by omega⟩)
      left_inv := fun x => by
        rcases x with v | e
        · simp only [Nat.mul_mod_right, ↓reduceDIte]
          apply congrArg Sum.inl; apply Subtype.ext
          have : 2 * (vIdx v).1 / 2 = (vIdx v).1 := by omega
          simpa [this] using hvIdx_get v
        · have hodd : (2 * (eIdx e).1 + 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceDIte]
          apply congrArg Sum.inr; apply Subtype.ext; apply Subtype.ext
          have : (2 * (eIdx e).1 + 1) / 2 = (eIdx e).1 := by omega
          simpa [mkEdge, this] using (heIdx_spec e).symm
      right_inv := fun a => by
        by_cases h : a.1 % 2 = 0
        · simp only [h, ↓reduceDIte]
          apply Fin.ext
          have hv := hvIdx_of ⟨a.1 / 2, by omega⟩
          have hval : (vIdx ⟨p[a.1 / 2]'(by omega), _⟩).1 = a.1 / 2 := congrArg Fin.val hv
          dsimp; omega
        · simp only [h, ↓reduceDIte]
          apply Fin.ext
          have he : eIdx (mkEdge ⟨a.1 / 2, by omega⟩) = ⟨a.1 / 2, by omega⟩ :=
            hedge_uniq _ _ (heIdx_spec (mkEdge ⟨a.1 / 2, by omega⟩)).symm
          have hval : (eIdx (mkEdge ⟨a.1 / 2, by omega⟩)).1 = a.1 / 2 := congrArg Fin.val he
          dsimp; omega }
  have hcyc_mod : ∀ (a b : ℕ), a < t → b < t → (a + 1) % t = b →
      ((2 * b + 2 * t - 2 * a) % (2 * t) ≤ 2) ∧
      ((2 * b + 2 * t - (2 * a + 1)) % (2 * t) ≤ 2) ∧
      (((2 * b + 1) + 2 * t - (2 * a + 1)) % (2 * t) ≤ 2) := by
    intro a b ha hb hmod
    by_cases ha1 : a + 1 < t
    · rw [Nat.mod_eq_of_lt ha1] at hmod
      refine ⟨?_, ?_, ?_⟩
      · have heq : 2 * b + 2 * t - 2 * a = 2 + 2 * t := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have heq : 2 * b + 2 * t - (2 * a + 1) = 1 + 2 * t := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have heq : 2 * b + 1 + 2 * t - (2 * a + 1) = 2 + 2 * t := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hae : a + 1 = t := by omega
      rw [hae, Nat.mod_self] at hmod
      subst hmod
      refine ⟨?_, ?_, ?_⟩
      · have heq : 2 * 0 + 2 * t - 2 * a = 2 := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      · have heq : 2 * 0 + 2 * t - (2 * a + 1) = 1 := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]; omega
      · have heq : 2 * 0 + 1 + 2 * t - (2 * a + 1) = 2 := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
  refine ⟨C, t, hCS, hCpos, hp_closed, ht3, ψ, ?_⟩
  intro x y hxy
  rw [totalGraph_adj_iff] at hxy
  rcases hxy with ⟨hne, hrel⟩
  refine ⟨fun h => hne (by have h' := ψ.injective h; subst h'; rfl), ?_⟩
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      have hadj : G.Adj p[vIdx u] p[vIdx v] := by simpa [hvIdx_get] using hrel
      dsimp only [ψ, Equiv.coe_fn_mk]
      rcases (hpadj_iff (vIdx u) (vIdx v)).mp hadj with h1 | h2
      · right; exact (hcyc_mod (vIdx u).1 (vIdx v).1 (vIdx u).isLt (vIdx v).isLt h1).1
      · left; exact (hcyc_mod (vIdx v).1 (vIdx u).1 (vIdx v).isLt (vIdx u).isLt h2).1
    | inr e =>
      have hmem : p[vIdx u] ∈ s(p[eIdx e], p[((eIdx e).1 + 1) % t]'(Nat.mod_lt _ (by omega))) := by
        simpa [hvIdx_get, heIdx_spec] using hrel
      simp only [Sym2.mem_iff] at hmem
      dsimp only [ψ, Equiv.coe_fn_mk]
      rcases hmem with h1 | h2
      · have hEq := (List.Nodup.getElem_inj_iff hpnd).mp h1
        right
        have heq : 2 * (eIdx e).1 + 1 + 2 * t - 2 * (vIdx u).1 = 1 + 2 * t := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have hEq := (List.Nodup.getElem_inj_iff hpnd).mp h2
        left
        exact (hcyc_mod (eIdx e).1 (vIdx u).1 (eIdx e).isLt (vIdx u).isLt hEq.symm).2.1
  | inr e =>
    cases y with
    | inl v =>
      have hmem : p[vIdx v] ∈ s(p[eIdx e], p[((eIdx e).1 + 1) % t]'(Nat.mod_lt _ (by omega))) := by
        simpa [hvIdx_get, heIdx_spec] using hrel
      simp only [Sym2.mem_iff] at hmem
      dsimp only [ψ, Equiv.coe_fn_mk]
      rcases hmem with h1 | h2
      · have hEq := (List.Nodup.getElem_inj_iff hpnd).mp h1
        left
        have heq : 2 * (eIdx e).1 + 1 + 2 * t - 2 * (vIdx v).1 = 1 + 2 * t := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have hEq := (List.Nodup.getElem_inj_iff hpnd).mp h2
        right
        exact (hcyc_mod (eIdx e).1 (vIdx v).1 (eIdx e).isLt (vIdx v).isLt hEq.symm).2.1
    | inr f =>
      have hef : eIdx e ≠ eIdx f := by
        intro h
        apply hne
        have heeq : (e.1 : Sym2 V) = (f.1 : Sym2 V) := by
          rw [heIdx_spec e, heIdx_spec f]; simp only [h]
        exact congrArg Sum.inr (Subtype.ext heeq)
      obtain ⟨w, hwe, hwf⟩ := hrel
      rw [heIdx_spec e] at hwe; rw [heIdx_spec f] at hwf
      simp only [Sym2.mem_iff] at hwe hwf
      dsimp only [ψ, Equiv.coe_fn_mk]
      rcases hwe with rfl | rfl
      · rcases hwf with h1 | h2
        · exact False.elim (hef (Fin.ext ((List.Nodup.getElem_inj_iff hpnd).mp h1)))
        · left
          have hEq := (List.Nodup.getElem_inj_iff hpnd).mp h2
          exact (hcyc_mod (eIdx f).1 (eIdx e).1 (eIdx f).isLt (eIdx e).isLt hEq.symm).2.2
      · rcases hwf with h1 | h2
        · right
          have hEq := (List.Nodup.getElem_inj_iff hpnd).mp h1
          exact (hcyc_mod (eIdx e).1 (eIdx f).1 (eIdx e).isLt (eIdx f).isLt hEq).2.2
        · have hEq := (List.Nodup.getElem_inj_iff hpnd).mp h2
          exfalso; apply hef; apply Fin.ext
          have he := (eIdx e).isLt; have hf := (eIdx f).isLt
          by_cases he1 : (eIdx e).1 + 1 < t <;> by_cases hf1 : (eIdx f).1 + 1 < t
          · rw [Nat.mod_eq_of_lt he1, Nat.mod_eq_of_lt hf1] at hEq; omega
          · rw [Nat.mod_eq_of_lt he1, show (eIdx f).1 + 1 = t by omega, Nat.mod_self] at hEq; omega
          · rw [show (eIdx e).1 + 1 = t by omega, Nat.mod_self, Nat.mod_eq_of_lt hf1] at hEq; omega
          · omega

private lemma decompose_closed_set {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      (∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) →
      ∃ (q : ℕ) (cs : List ℕ),
        (∀ n ∈ cs, n = 6 ∨ 8 ≤ n) ∧
        ∃ φ : ({v : V // v ∈ S} ⊕ {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ S}) ≃ SUVert q cs,
          ∀ x y,
            (totalGraph G).Adj (Sum.map Subtype.val Subtype.val x)
              (Sum.map Subtype.val Subtype.val y) →
            (SUGraph q cs).Adj (φ x) (φ y) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hSk hclosed
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine ⟨0, [], fun _ h => by simp at h, ?_, ?_⟩
      · exact
          { toFun := fun x =>
              (show False from by
                rcases x with ⟨v, hv⟩ | ⟨⟨e, he⟩, heS⟩
                · exact Finset.notMem_empty v hv
                · obtain ⟨u, w, rfl, _⟩ := edge_endpoints he
                  exact Finset.notMem_empty u (heS u (Sym2.mem_mk_left u w))).elim
            invFun := fun y => by
              rcases y with a | ⟨i, _⟩
              · exact Fin.elim0 a
              · exact Fin.elim0 i
            left_inv := fun x => by
              rcases x with ⟨v, hv⟩ | ⟨⟨e, he⟩, heS⟩
              · exact False.elim (Finset.notMem_empty v hv)
              · obtain ⟨u, w, rfl, _⟩ := edge_endpoints he
                exact False.elim (Finset.notMem_empty u (heS u (Sym2.mem_mk_left u w)))
            right_inv := fun y => by
              rcases y with a | ⟨i, _⟩
              · exact Fin.elim0 a
              · exact Fin.elim0 i }
      · intro x; rcases x with ⟨v, hv⟩ | ⟨⟨e, he⟩, heS⟩
        · exact False.elim (Finset.notMem_empty v hv)
        · obtain ⟨u, w, rfl, _⟩ := edge_endpoints he
          exact False.elim (Finset.notMem_empty u (heS u (Sym2.mem_mk_left u w)))
    · have hSdiff_closed : ∀ (C : Finset V), (∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) →
          ∀ u ∈ S \ C, ∀ v, G.Adj u v → v ∈ S \ C := by
        intro C hCcl u hu v huv
        rw [Finset.mem_sdiff] at hu ⊢
        exact ⟨hclosed u hu.1 v huv, fun hvC => hu.2 (hCcl v hvC u huv.symm)⟩
      by_cases hdeg1 : ∃ v₀ ∈ S, G.degree v₀ ≤ 1
      · obtain ⟨v₀, hv₀S, hv₀deg⟩ := hdeg1
        obtain ⟨C, t, hCS, hCpos, hp_closed, ht1, ψ, hψ_hom⟩ :=
          decompose_path_comp G hdeg S hclosed v₀ hv₀S hv₀deg
        have hSdiff_card : (S \ C).card < k := by
          have hCleS : C.card ≤ S.card := Finset.card_le_card hCS
          rw [Finset.card_sdiff_of_subset hCS]; omega
        obtain ⟨q', cs', hcs', φ', hφ'⟩ :=
          ih (S \ C).card hSdiff_card (S \ C) rfl (hSdiff_closed C hp_closed)
        let m := 2 * t - 1
        let combine : Fin m ⊕ SUVert q' cs' ≃ SUVert (m + q') cs' :=
          { toFun := fun z =>
              match z with
              | Sum.inl a => Sum.inl ⟨a.1, by omega⟩
              | Sum.inr (Sum.inl b) => Sum.inl ⟨m + b.1, by omega⟩
              | Sum.inr (Sum.inr p) => Sum.inr p
            invFun := fun z =>
              match z with
              | Sum.inl a =>
                if h : a.1 < m then Sum.inl ⟨a.1, h⟩
                else Sum.inr (Sum.inl ⟨a.1 - m, by omega⟩)
              | Sum.inr p => Sum.inr (Sum.inr p)
            left_inv := fun z => by
              rcases z with a | (b | p)
              · dsimp only; rw [dif_pos a.isLt]
              · have hnot : ¬ m + b.1 < m := by omega
                dsimp only; rw [dif_neg hnot]
                apply congrArg Sum.inr; apply congrArg Sum.inl; apply Fin.ext; dsimp; omega
              · rfl
            right_inv := fun z => by
              rcases z with a | p
              · by_cases h : a.1 < m
                · dsimp only; rw [dif_pos h]
                · dsimp only; rw [dif_neg h]; apply congrArg Sum.inl; apply Fin.ext; dsimp; omega
              · rfl }
        let φ := ((split_closed_equiv G S C hCS hp_closed).trans (Equiv.sumCongr ψ φ')).trans combine
        refine ⟨m + q', cs', hcs', φ, ?_⟩
        intro x y hxy
        rw [split_closed_val G S C hCS hp_closed x, split_closed_val G S C hCS hp_closed y] at hxy
        simp only [φ, Equiv.trans_apply, Equiv.sumCongr_apply]
        cases hx : split_closed_equiv G S C hCS hp_closed x with
        | inl x₁ =>
          cases hy : split_closed_equiv G S C hCS hp_closed y with
          | inl y₁ =>
            rw [hx, hy] at hxy
            have hadj := hψ_hom x₁ y₁ hxy
            simp only [combine, Equiv.coe_fn_mk, Sum.map_inl, SUGraph, PathSq] at hadj ⊢
            exact ⟨fun h => hadj.1 (Fin.ext (congrArg (fun z : Fin (m + q') => z.1) h)), hadj.2.1, hadj.2.2⟩
          | inr y₂ =>
            rw [hx, hy] at hxy
            exact False.elim (no_cross_closed G S C hp_closed x₁ y₂ hxy)
        | inr x₂ =>
          cases hy : split_closed_equiv G S C hCS hp_closed y with
          | inl y₁ =>
            rw [hx, hy] at hxy
            exact False.elim (no_cross_closed G S C hp_closed y₁ x₂ hxy.symm)
          | inr y₂ =>
            rw [hx, hy] at hxy
            have hadj := hφ' x₂ y₂ hxy
            cases hx' : φ' x₂ with
            | inl a =>
              cases hy' : φ' y₂ with
              | inl b =>
                rw [hx', hy'] at hadj
                simp only [Sum.map_inr, hx', hy', combine, Equiv.coe_fn_mk, SUGraph, PathSq] at hadj ⊢
                have h1 := hadj.2.1; have h2 := hadj.2.2
                exact ⟨fun h => hadj.1 (Fin.ext (by have := congrArg (fun z : Fin (m + q') => z.1) h; dsimp at this; omega)),
                  by omega, by omega⟩
              | inr _ => rw [hx', hy'] at hadj; exact False.elim hadj
            | inr p₁ =>
              cases hy' : φ' y₂ with
              | inl _ => rw [hx', hy'] at hadj; exact False.elim hadj
              | inr p₂ =>
                rw [hx', hy'] at hadj
                simp only [Sum.map_inr, hx', hy', combine, Equiv.coe_fn_mk]
                exact hadj
      · push Not at hdeg1
        have hdeg2 : ∀ v ∈ S, G.degree v = 2 := fun v hv => by
          have := hdeg v; have := hdeg1 v hv; omega
        obtain ⟨v₀, hv₀S⟩ := hSne
        obtain ⟨C, t, hCS, hCpos, hp_closed, ht3, ψ, hψ_hom⟩ :=
          decompose_cycle_comp G hdeg S hclosed hdeg2 v₀ hv₀S
        have hSdiff_card : (S \ C).card < k := by
          have hCleS : C.card ≤ S.card := Finset.card_le_card hCS
          rw [Finset.card_sdiff_of_subset hCS]; omega
        obtain ⟨q', cs', hcs', φ', hφ'⟩ :=
          ih (S \ C).card hSdiff_card (S \ C) rfl (hSdiff_closed C hp_closed)
        let combine : Fin (2 * t) ⊕ SUVert q' cs' ≃ SUVert q' ((2 * t) :: cs') :=
          { toFun := fun z =>
              match z with
              | Sum.inl a => Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, a⟩
              | Sum.inr (Sum.inl b) => Sum.inl b
              | Sum.inr (Sum.inr ⟨i, b⟩) => Sum.inr ⟨⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩, b⟩
            invFun := fun z =>
              match z with
              | Sum.inl b => Sum.inr (Sum.inl b)
              | Sum.inr ⟨i, b⟩ =>
                if hi : i.1 = 0 then
                  Sum.inl (Fin.cast (by have : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi; subst this; rfl) b)
                else
                  Sum.inr (Sum.inr ⟨⟨i.1 - 1, by have hilt := i.isLt; simp only [List.length_cons] at hilt; omega⟩,
                    Fin.cast (by
                      cases i with | mk v hv =>
                        cases v with
                        | zero => exact absurd rfl hi
                        | succ m => rfl) b⟩)
            left_inv := fun z => by
              rcases z with a | (b | ⟨i, b⟩)
              · dsimp only; rw [dif_pos rfl]; exact congrArg Sum.inl (Fin.ext rfl)
              · rfl
              · dsimp only; rw [dif_neg (Nat.succ_ne_zero i.1)]
                apply congrArg Sum.inr; apply congrArg Sum.inr
                exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))
            right_inv := fun z => by
              rcases z with b | ⟨i, b⟩
              · rfl
              · by_cases hi : i.1 = 0
                · have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
                  subst hi0; dsimp only; rw [dif_pos rfl]
                  exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
                · dsimp only; rw [dif_neg hi]
                  apply congrArg Sum.inr
                  cases i with | mk v hv =>
                    cases v with
                    | zero => exact absurd rfl hi
                    | succ m => exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl)) }
        let φ := ((split_closed_equiv G S C hCS hp_closed).trans (Equiv.sumCongr ψ φ')).trans combine
        have hcs_new : ∀ n ∈ (2 * t) :: cs', n = 6 ∨ 8 ≤ n := by
          intro n hn
          simp only [List.mem_cons] at hn
          rcases hn with rfl | hn'
          · omega
          · exact hcs' n hn'
        refine ⟨q', (2 * t) :: cs', hcs_new, φ, ?_⟩
        intro x y hxy
        rw [split_closed_val G S C hCS hp_closed x, split_closed_val G S C hCS hp_closed y] at hxy
        simp only [φ, Equiv.trans_apply, Equiv.sumCongr_apply]
        cases hx : split_closed_equiv G S C hCS hp_closed x with
        | inl x₁ =>
          cases hy : split_closed_equiv G S C hCS hp_closed y with
          | inl y₁ =>
            rw [hx, hy] at hxy
            dsimp only [Sum.map_inl, combine, Equiv.coe_fn_mk, SUGraph]
            exact ⟨rfl, hψ_hom x₁ y₁ hxy⟩
          | inr y₂ =>
            rw [hx, hy] at hxy
            exact False.elim (no_cross_closed G S C hp_closed x₁ y₂ hxy)
        | inr x₂ =>
          cases hy : split_closed_equiv G S C hCS hp_closed y with
          | inl y₁ =>
            rw [hx, hy] at hxy
            exact False.elim (no_cross_closed G S C hp_closed y₁ x₂ hxy.symm)
          | inr y₂ =>
            rw [hx, hy] at hxy
            have hadj := hφ' x₂ y₂ hxy
            cases hx' : φ' x₂ with
            | inl a =>
              cases hy' : φ' y₂ with
              | inl b =>
                rw [hx', hy'] at hadj
                simp only [Sum.map_inr, hx', hy', combine, Equiv.coe_fn_mk]
                exact hadj
              | inr _ => rw [hx', hy'] at hadj; exact False.elim hadj
            | inr p₁ =>
              cases hy' : φ' y₂ with
              | inl _ => rw [hx', hy'] at hadj; exact False.elim hadj
              | inr p₂ =>
                rw [hx', hy'] at hadj
                rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
                obtain ⟨rfl, hadjC⟩ := hadj
                dsimp only [Sum.map_inr]
                rw [hx', hy']
                dsimp only [combine, Equiv.coe_fn_mk, SUGraph]
                exact ⟨rfl, hadjC⟩

end OMA.P_arxiv_1803_07450_R1_H2

theorem OMA.solution : OMA.R_arxiv_1803_07450_R1.H2 := by
  intro V _ G _ hmax _ _
  classical
  have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v => hmax ▸ G.degree_le_maxDegree v
  obtain ⟨q, cs, hcs, φ₀, hφ₀⟩ :=
    OMA.P_arxiv_1803_07450_R1_H2.decompose_closed_set G hdeg
      (Finset.univ : Finset V).card Finset.univ rfl (fun _ _ v _ => Finset.mem_univ v)
  let eUniv : (V ⊕ G.edgeSet) ≃
      ({v : V // v ∈ (Finset.univ : Finset V)} ⊕
       {e : G.edgeSet // ∀ v ∈ (e : Sym2 V), v ∈ (Finset.univ : Finset V)}) :=
    Equiv.sumCongr
      { toFun := fun v => ⟨v, Finset.mem_univ v⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      { toFun := fun e => ⟨e, fun v _ => Finset.mem_univ v⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hhom : ∀ x y, (OMA.S_arxiv_1803_07450.totalGraph G).Adj x y →
      (OMA.P_arxiv_1803_07450_R1_H2.SUGraph q cs).Adj (φ₀ (eUniv x)) (φ₀ (eUniv y)) := by
    intro x y hxy
    apply hφ₀ (eUniv x) (eUniv y)
    have hx : Sum.map Subtype.val Subtype.val (eUniv x) = x := by cases x <;> rfl
    have hy : Sum.map Subtype.val Subtype.val (eUniv y) = y := by cases y <;> rfl
    rwa [hx, hy]
  exact OMA.P_arxiv_1803_07450_R1_H2.isEquitablyChoosable_of_eq4 _
    (OMA.P_arxiv_1803_07450_R1_H2.eq4_of_hom_equiv (eUniv.trans φ₀) hhom
      (OMA.P_arxiv_1803_07450_R1_H2.eq4_squareUnion (q + cs.sum) q cs rfl hcs))
