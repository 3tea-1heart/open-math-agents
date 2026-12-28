import OMAReductions.R_RingelConjecture_ringel_conjecture_R2_H2_R1

/-
Proof of RingelConjecture.ringel_conjecture.R2.H2.R1.H1:
Every tree `T` of radius at most 2 (`∃ c : V, ∀ v : V, T.dist c v ≤ 2`) with `n` edges
admits a cyclic Ringel decomposition of `K_{2n+1}` via an explicit ρ-labeling
`g : V ↪ Fin (2 * n + 1)` realizing every edge difference `1, ..., n`:
- `g(c) = 0` at the center `c`,
- `g(u_j) = j + 1` (`0 ≤ j < k`) at the neighbors `U` of `c` (edge differences `1, ..., k`),
- `g(w) = (parIdx w + 1) + (k + 1 + rank w)` at the depth-2 leaves `L`, where `rank : L ≃ Fin (n - k)`
  orders leaves monotonically by their unique parent `parIdx w ∈ Fin k` (edge differences `k + 1, ..., n`).
-/

namespace RingelRadiusTwoProof

open SimpleGraph Finset
open scoped Classical

private lemma rho_implies_ringel {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (n : ℕ) (hn : T.edgeSet.ncard = n)
    (g : V ↪ Fin (2 * n + 1))
    (hbd : ∀ u v : V, T.Adj u v → (g u).val < (g v).val → (g v).val - (g u).val ≤ n)
    (hrho : ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  let E : Fin (2 * n + 1) ≃ ZMod (2 * n + 1) := ZMod.finEquiv (2 * n + 1)
  let gv : V → ZMod (2 * n + 1) := fun v => ((g v).val : ZMod (2 * n + 1))
  have hgv_inj : Function.Injective gv := by
    intro u v heq
    have hu : (gv u).val = (g u).val := ZMod.val_natCast_of_lt (g u).isLt
    have hv : (gv v).val = (g v).val := ZMod.val_natCast_of_lt (g v).isLt
    exact g.injective (Fin.ext (by rw [← hu, ← hv, heq]))
  let elen : Sym2 V → ℕ := Sym2.lift ⟨fun u v =>
      if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val,
    fun u v => by
      dsimp only
      by_cases h1 : (g u).val ≤ (g v).val <;> by_cases h2 : (g v).val ≤ (g u).val
      · have : (g u).val = (g v).val := le_antisymm h1 h2
        simp [this]
      · simp [h1, h2]
      · simp [h1, h2]
      · omega⟩
  have helen_mk : ∀ u v : V, elen s(u, v) =
      if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val :=
    fun _ _ => rfl
  have hcard_ef : T.edgeFinset.card = n := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact hn
  have himg_sub : (Finset.univ : Finset (Fin n)).image (fun d => d.val + 1) ⊆
      T.edgeFinset.image elen := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨d, _, rfl⟩ := hx
    obtain ⟨u, v, huv, hdiff⟩ := hrho d
    refine ⟨s(u, v), mem_edgeFinset.mpr huv, ?_⟩
    rw [helen_mk, if_pos (by omega)]
    omega
  have himg_card : (T.edgeFinset.image elen).card = T.edgeFinset.card := by
    have h1 : (T.edgeFinset.image elen).card ≤ T.edgeFinset.card := Finset.card_image_le
    have h2 : n ≤ (T.edgeFinset.image elen).card := by
      have hc : ((Finset.univ : Finset (Fin n)).image (fun d => d.val + 1)).card = n := by
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega)),
          Finset.card_univ, Fintype.card_fin]
      rw [← hc]
      exact Finset.card_le_card himg_sub
    omega
  have helen_inj : Set.InjOn elen (T.edgeFinset : Set (Sym2 V)) :=
    Finset.injOn_of_card_image_eq himg_card
  let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i =>
    ⟨fun v => E.symm (gv v + E i), fun u v heq => hgv_inj (add_right_cancel (E.symm.injective heq))⟩
  have hEf : ∀ i v, E (f i v) = gv v + E i := fun i v => E.apply_symm_apply _
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ x y =>
      change (T.map (f i)).Adj x y at he1
      change (T.map (f j)).Adj x y at he2
      rw [map_adj] at he1 he2
      rcases he1 with ⟨u₁, v₁, he1_mem, hx1, hy1⟩
      rcases he2 with ⟨u₂, v₂, he2_mem, hx2, hy2⟩
      have hs : s(f i u₁, f i v₁) = s(f j u₂, f j v₂) := by
        rw [hx1, hy1, hx2, hy2]
      have hlt_ord : ∀ a b : V, T.Adj a b → (g a).val ≠ (g b).val := fun a b hab h =>
        T.ne_of_adj hab (g.injective (Fin.ext h))
      have hori : ∀ a b : V, T.Adj a b →
          ∃ a' b' : V, s(a, b) = s(a', b') ∧ T.Adj a' b' ∧ (g a').val < (g b').val := by
        intro a b hab
        rcases lt_or_gt_of_ne (hlt_ord a b hab) with hlt | hgt
        · exact ⟨a, b, rfl, hab, hlt⟩
        · exact ⟨b, a, Sym2.eq_swap, hab.symm, hgt⟩
      obtain ⟨a₁, b₁, hs1, hadj1, hlt1⟩ := hori u₁ v₁ he1_mem
      obtain ⟨a₂, b₂, hs2, hadj2, hlt2⟩ := hori u₂ v₂ he2_mem
      have hs' : s(f i a₁, f i b₁) = s(f j a₂, f j b₂) := by
        have h1 : s(f i u₁, f i v₁) = s(f i a₁, f i b₁) := by
          simpa only [Sym2.map_mk] using congrArg (Sym2.map (f i)) hs1
        have h2 : s(f j u₂, f j v₂) = s(f j a₂, f j b₂) := by
          simpa only [Sym2.map_mk] using congrArg (Sym2.map (f j)) hs2
        exact h1.symm.trans (hs.trans h2)
      let d₁ : ℕ := (g b₁).val - (g a₁).val
      let d₂ : ℕ := (g b₂).val - (g a₂).val
      have hd1_pos : 1 ≤ d₁ := by omega
      have hd1_le : d₁ ≤ n := hbd a₁ b₁ hadj1 hlt1
      have hd2_pos : 1 ≤ d₂ := by omega
      have hd2_le : d₂ ≤ n := hbd a₂ b₂ hadj2 hlt2
      have hdiff1 : gv b₁ - gv a₁ = (d₁ : ZMod (2 * n + 1)) := by
        dsimp only [gv, d₁]
        rw [← Nat.cast_sub (le_of_lt hlt1)]
      have hdiff2 : gv b₂ - gv a₂ = (d₂ : ZMod (2 * n + 1)) := by
        dsimp only [gv, d₂]
        rw [← Nat.cast_sub (le_of_lt hlt2)]
      rw [Sym2.eq_iff] at hs'
      rcases hs' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hEa : gv a₁ + E i = gv a₂ + E j := by simpa only [hEf] using congrArg E ha
        have hEb : gv b₁ + E i = gv b₂ + E j := by simpa only [hEf] using congrArg E hb
        have hdeq : (d₁ : ZMod (2 * n + 1)) = (d₂ : ZMod (2 * n + 1)) := by
          rw [← hdiff1, ← hdiff2]
          calc gv b₁ - gv a₁ = (gv b₁ + E i) - (gv a₁ + E i) := by abel
            _ = (gv b₂ + E j) - (gv a₂ + E j) := by rw [hEa, hEb]
            _ = gv b₂ - gv a₂ := by abel
        have hd_nat : d₁ = d₂ := by
          have hv1 : ((d₁ : ZMod (2 * n + 1))).val = d₁ := ZMod.val_natCast_of_lt (by omega)
          have hv2 : ((d₂ : ZMod (2 * n + 1))).val = d₂ := ZMod.val_natCast_of_lt (by omega)
          rw [← hv1, ← hv2, hdeq]
        have hel_eq : elen s(a₁, b₁) = elen s(a₂, b₂) := by
          rw [helen_mk, helen_mk, if_pos (le_of_lt hlt1), if_pos (le_of_lt hlt2)]
          exact hd_nat
        have hedge_eq : s(a₁, b₁) = s(a₂, b₂) :=
          helen_inj (Finset.mem_coe.mpr (mem_edgeFinset.mpr hadj1))
            (Finset.mem_coe.mpr (mem_edgeFinset.mpr hadj2)) hel_eq
        rw [Sym2.eq_iff] at hedge_eq
        rcases hedge_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij (E.injective (add_left_cancel hEa))
        · omega
      · have hEa : gv a₁ + E i = gv b₂ + E j := by simpa only [hEf] using congrArg E ha
        have hEb : gv b₁ + E i = gv a₂ + E j := by simpa only [hEf] using congrArg E hb
        have hsum0 : ((d₁ + d₂ : ℕ) : ZMod (2 * n + 1)) = 0 := by
          rw [Nat.cast_add, ← hdiff1, ← hdiff2]
          calc gv b₁ - gv a₁ + (gv b₂ - gv a₂)
              = (gv b₁ + E i) - (gv a₁ + E i) + ((gv b₂ + E j) - (gv a₂ + E j)) := by abel
            _ = (gv a₂ + E j) - (gv b₂ + E j) + ((gv b₂ + E j) - (gv a₂ + E j)) := by rw [hEa, hEb]
            _ = 0 := by abel
        have hval := congrArg ZMod.val hsum0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega
  · ext x y
    simp only [iSup_adj, map_adj, top_adj]
    constructor
    · rintro ⟨i, u, v, huv, rfl, rfl⟩
      exact fun heq => T.ne_of_adj huv ((f i).injective heq)
    · intro hxy
      let d : ZMod (2 * n + 1) := E y - E x
      have hd_ne : d ≠ 0 := fun h => hxy (E.injective (sub_eq_zero.mp h).symm)
      have hd_pos : 0 < d.val := by
        by_contra h
        exact hd_ne ((ZMod.val_eq_zero d).mp (by omega))
      have hd_lt : d.val < 2 * n + 1 := d.val_lt
      by_cases hle : d.val ≤ n
      · obtain ⟨u, v, huv, hdiff⟩ := hrho ⟨d.val - 1, by omega⟩
        dsimp only at hdiff
        let i : Fin (2 * n + 1) := E.symm (E x - gv u)
        refine ⟨i, u, v, huv, ?_, ?_⟩
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          abel
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          have hgv_diff : gv v - gv u = d := by
            dsimp only [gv]
            rw [← Nat.cast_sub (by omega)]
            have : (g v).val - (g u).val = d.val := by omega
            rw [this, ZMod.natCast_zmod_val]
          calc gv v + (E x - gv u) = (gv v - gv u) + E x := by abel
            _ = (E y - E x) + E x := by rw [hgv_diff]
            _ = E y := by abel
      · let d' : ℕ := 2 * n + 1 - d.val
        have hd'_pos : 1 ≤ d' := by omega
        have hd'_le : d' ≤ n := by omega
        obtain ⟨u, v, huv, hdiff⟩ := hrho ⟨d' - 1, by omega⟩
        dsimp only at hdiff
        let i : Fin (2 * n + 1) := E.symm (E y - gv u)
        refine ⟨i, v, u, huv.symm, ?_, ?_⟩
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          have hgv_diff : gv v - gv u = -d := by
            dsimp only [gv]
            rw [← Nat.cast_sub (by omega)]
            have h1 : (g v).val - (g u).val = d' := by omega
            rw [h1]
            have hsum : ((d' + d.val : ℕ) : ZMod (2 * n + 1)) = 0 := by
              rw [show d' + d.val = 2 * n + 1 by omega]
              exact ZMod.natCast_self (2 * n + 1)
            rw [Nat.cast_add, ZMod.natCast_zmod_val] at hsum
            exact eq_neg_of_add_eq_zero_left hsum
          calc gv v + (E y - gv u) = (gv v - gv u) + E y := by abel
            _ = -(E y - E x) + E y := by rw [hgv_diff]
            _ = E x := by abel
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          abel

private lemma radius_two_rho {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (c : V) (hdist : ∀ v : V, T.dist c v ≤ 2)
    (n : ℕ) (hn : T.edgeSet.ncard = n) :
    ∃ g : V ↪ Fin (2 * n + 1),
      (∀ u v : V, T.Adj u v → (g u).val < (g v).val → (g v).val - (g u).val ≤ n) ∧
      (∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val) := by
  let U : Finset V := Finset.univ.filter (fun u => T.Adj c u)
  let L : Finset V := (Finset.univ.erase c) \ U
  have hcU : c ∉ U := by simp [U]
  have hcL : c ∉ L := by simp [L]
  have hdisj : Disjoint U L := Finset.disjoint_sdiff
  have hmem_tri : ∀ v : V, v = c ∨ v ∈ U ∨ v ∈ L := by
    intro v
    by_cases hvc : v = c
    · exact Or.inl hvc
    · by_cases hvU : v ∈ U
      · exact Or.inr (Or.inl hvU)
      · right; right
        simp [L, hvc, hvU]
  have hcard_V : Fintype.card V = 1 + U.card + L.card := by
    have h1 : (Finset.univ.erase c).card + 1 = Fintype.card V := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
      omega
    have hUsub : U ⊆ Finset.univ.erase c := by
      intro u hu
      rw [Finset.mem_erase]
      exact ⟨fun h => hcU (h ▸ hu), Finset.mem_univ u⟩
    have h2 : U.card + L.card = (Finset.univ.erase c).card := by
      dsimp only [L]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub]
      have := Finset.card_le_card hUsub
      omega
    omega
  have hn_eq : U.card + L.card = n := by
    have h1 := hT.card_edgeFinset
    rw [← Set.ncard_coe_finset, coe_edgeFinset, hn] at h1
    omega
  -- Every vertex in L has a unique neighbor in U
  have hex_par : ∀ w ∈ L, ∃ u ∈ U, T.Adj u w := by
    intro w hw
    have hwc : w ≠ c := by
      simp only [L, Finset.mem_sdiff, Finset.mem_erase] at hw
      exact hw.1.1
    have hwnU : ¬ T.Adj c w := by
      simp only [L, U, Finset.mem_sdiff, Finset.mem_filter] at hw
      intro h; exact hw.2 ⟨Finset.mem_univ w, h⟩
    obtain ⟨p, hp⟩ := (hT.connected c w).exists_walk_length_eq_dist
    have hlen : p.length ≤ 2 := hp.symm ▸ hdist w
    cases p with
    | nil => exact absurd rfl hwc
    | @cons _ u _ hcu p1 =>
      cases p1 with
      | nil => exact absurd hcu hwnU
      | @cons _ z _ huz p2 =>
        cases p2 with
        | nil => exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩, huz⟩
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  have huniq_par : ∀ w ∈ L, ∀ u₁ ∈ U, ∀ u₂ ∈ U, T.Adj u₁ w → T.Adj u₂ w → u₁ = u₂ := by
    intro w hw u₁ hu₁ u₂ hu₂ h1 h2
    have hwc : w ≠ c := by
      simp only [L, Finset.mem_sdiff, Finset.mem_erase] at hw; exact hw.1.1
    have hcu₁ : T.Adj c u₁ := (Finset.mem_filter.mp hu₁).2
    have hcu₂ : T.Adj c u₂ := (Finset.mem_filter.mp hu₂).2
    let p₁ : T.Walk c w := Walk.cons hcu₁ (Walk.cons h1 Walk.nil)
    let p₂ : T.Walk c w := Walk.cons hcu₂ (Walk.cons h2 Walk.nil)
    have hp₁ : p₁.IsPath := by
      rw [Walk.isPath_def]
      simp [p₁, hcu₁.ne, h1.ne, hwc.symm]
    have hp₂ : p₂.IsPath := by
      rw [Walk.isPath_def]
      simp [p₂, hcu₂.ne, h2.ne, hwc.symm]
    have heq : p₁ = p₂ := (hT.existsUnique_path c w).unique hp₁ hp₂
    have hsup := congrArg Walk.support heq
    simp only [p₁, p₂, Walk.support_cons, Walk.support_nil, List.cons.injEq] at hsup
    exact hsup.2.1
  -- No edges inside U
  have hno_U : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ T.Adj u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂ hadj
    have hcu₁ : T.Adj c u₁ := (Finset.mem_filter.mp hu₁).2
    have hcu₂ : T.Adj c u₂ := (Finset.mem_filter.mp hu₂).2
    let p₁ : T.Walk c u₁ := Walk.cons hcu₁ Walk.nil
    let p₂ : T.Walk c u₁ := Walk.cons hcu₂ (Walk.cons hadj.symm Walk.nil)
    have hp₁ : p₁.IsPath := by
      rw [Walk.isPath_def]; simp [p₁, hcu₁.ne]
    have hp₂ : p₂.IsPath := by
      rw [Walk.isPath_def]; simp [p₂, hcu₂.ne, hadj.ne.symm, hcu₁.ne]
    have heq : p₁ = p₂ := (hT.existsUnique_path c u₁).unique hp₁ hp₂
    have hlen := congrArg Walk.length heq
    simp [p₁, p₂] at hlen
  -- No edges inside L
  have hno_L : ∀ w₁ ∈ L, ∀ w₂ ∈ L, ¬ T.Adj w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hadj
    obtain ⟨u₁, hu₁, hadj₁⟩ := hex_par w₁ hw₁
    obtain ⟨u₂, hu₂, hadj₂⟩ := hex_par w₂ hw₂
    have hwc₁ : w₁ ≠ c := by simp only [L, Finset.mem_sdiff, Finset.mem_erase] at hw₁; exact hw₁.1.1
    have hwc₂ : w₂ ≠ c := by simp only [L, Finset.mem_sdiff, Finset.mem_erase] at hw₂; exact hw₂.1.1
    have hcu₁ : T.Adj c u₁ := (Finset.mem_filter.mp hu₁).2
    have hcu₂ : T.Adj c u₂ := (Finset.mem_filter.mp hu₂).2
    by_cases hu : u₁ = u₂
    · subst hu
      let p₁ : T.Walk u₁ w₁ := Walk.cons hadj₁ Walk.nil
      let p₂ : T.Walk u₁ w₁ := Walk.cons hadj₂ (Walk.cons hadj.symm Walk.nil)
      have hp₁ : p₁.IsPath := by rw [Walk.isPath_def]; simp [p₁, hadj₁.ne]
      have hp₂ : p₂.IsPath := by rw [Walk.isPath_def]; simp [p₂, hadj₂.ne, hadj.ne.symm, hadj₁.ne]
      have heq := congrArg Walk.length ((hT.existsUnique_path u₁ w₁).unique hp₁ hp₂)
      simp [p₁, p₂] at heq
    · have hu₂w₁ : u₂ ≠ w₁ := fun h => Finset.disjoint_left.mp hdisj hu₂ (h ▸ hw₁)
      let p₁ : T.Walk c w₁ := Walk.cons hcu₁ (Walk.cons hadj₁ Walk.nil)
      let p₂ : T.Walk c w₁ := Walk.cons hcu₂ (Walk.cons hadj₂ (Walk.cons hadj.symm Walk.nil))
      have hp₁ : p₁.IsPath := by
        rw [Walk.isPath_def]; simp [p₁, hcu₁.ne, hadj₁.ne, hwc₁.symm]
      have hp₂ : p₂.IsPath := by
        rw [Walk.isPath_def]
        simp [p₂, hcu₂.ne, hadj₂.ne, hadj.ne.symm, hwc₁.symm, hwc₂.symm, hu₂w₁]
      have heq := congrArg Walk.length ((hT.existsUnique_path c w₁).unique hp₁ hp₂)
      simp [p₁, p₂] at heq
  -- Parent function on V (valid on L)
  let par : V → V := fun w => if hw : w ∈ L then (hex_par w hw).choose else c
  have hpar_U : ∀ w (hw : w ∈ L), par w ∈ U := fun w hw => by
    simp only [par, dif_pos hw]; exact (hex_par w hw).choose_spec.1
  have hpar_adj : ∀ w (hw : w ∈ L), T.Adj (par w) w := fun w hw => by
    simp only [par, dif_pos hw]; exact (hex_par w hw).choose_spec.2
  have hpar_eq : ∀ w (hw : w ∈ L), ∀ u ∈ U, T.Adj u w → par w = u := fun w hw u hu hadj =>
    huniq_par w hw (par w) (hpar_U w hw) u hu (hpar_adj w hw) hadj
  -- Enumerate U and buckets of L by parent
  let k : ℕ := U.card
  let eU : Fin k ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let parIdx : ∀ w, w ∈ L → Fin k := fun w hw => eU.symm ⟨par w, hpar_U w hw⟩
  let bucket : Fin k → Finset V := fun j => L.filter (fun w => par w = (eU j).val)
  have hbucket_mem : ∀ w (hw : w ∈ L), w ∈ bucket (parIdx w hw) := by
    intro w hw
    simp only [bucket, Finset.mem_filter, parIdx]
    exact ⟨hw, by simp⟩
  have hbucket_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin k)) bucket := by
    intro i _ j _ hij
    change Disjoint (bucket i) (bucket j)
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [bucket, Finset.mem_filter] at hwi hwj
    exact hij (eU.injective (Subtype.ext (hwi.2.symm.trans hwj.2)))
  have hbucket_biUnion : (Finset.univ : Finset (Fin k)).biUnion bucket = L := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter]
    constructor
    · rintro ⟨_, hw, _⟩; exact hw
    · intro hw; exact ⟨parIdx w hw, hw, by simp [parIdx]⟩
  have hsum_buckets : ∑ j : Fin k, (bucket j).card = L.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hbucket_disj (Set.mem_univ i) (Set.mem_univ j) hij),
      hbucket_biUnion]
  let offset : Fin k → ℕ := fun j =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (bucket i).card
  let eB : ∀ j : Fin k, Fin (bucket j).card ≃ bucket j := fun j =>
    (Fintype.equivFinOfCardEq (Fintype.card_coe (bucket j))).symm
  let rank : ∀ w, w ∈ L → ℕ := fun w hw =>
    let j := parIdx w hw
    offset j + ((eB j).symm ⟨w, hbucket_mem w hw⟩).val
  have hoffset_step : ∀ j₁ j₂ : Fin k, j₁.val < j₂.val →
      offset j₁ + (bucket j₁).card ≤ offset j₂ := by
    intro j₁ j₂ hlt
    have hsub : insert j₁ (Finset.univ.filter (fun i : Fin k => i.val < j₁.val)) ⊆
        Finset.univ.filter (fun i : Fin k => i.val < j₂.val) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | hi
      · exact hlt
      · omega
    have hnot : j₁ ∉ Finset.univ.filter (fun i : Fin k => i.val < j₁.val) := by simp
    calc offset j₁ + (bucket j₁).card
        = ∑ i ∈ insert j₁ (Finset.univ.filter (fun i : Fin k => i.val < j₁.val)), (bucket i).card := by
          rw [Finset.sum_insert hnot]; ring
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j₂.val), (bucket i).card :=
          Finset.sum_le_sum_of_subset hsub
  have hoffset_add_le : ∀ j : Fin k, offset j + (bucket j).card ≤ L.card := by
    intro j
    have hnot : j ∉ Finset.univ.filter (fun i : Fin k => i.val < j.val) := by simp
    calc offset j + (bucket j).card
        = ∑ i ∈ insert j (Finset.univ.filter (fun i : Fin k => i.val < j.val)), (bucket i).card := by
          rw [Finset.sum_insert hnot]; ring
      _ ≤ ∑ i : Fin k, (bucket i).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = L.card := hsum_buckets
  have hrank_lt : ∀ w (hw : w ∈ L), rank w hw < L.card := by
    intro w hw
    have h1 := ((eB (parIdx w hw)).symm ⟨w, hbucket_mem w hw⟩).isLt
    have h2 := hoffset_add_le (parIdx w hw)
    dsimp only [rank]
    omega
  have hrank_mono : ∀ w₁ (hw₁ : w₁ ∈ L) w₂ (hw₂ : w₂ ∈ L),
      (parIdx w₁ hw₁).val < (parIdx w₂ hw₂).val → rank w₁ hw₁ < rank w₂ hw₂ := by
    intro w₁ hw₁ w₂ hw₂ hlt
    have h1 := ((eB (parIdx w₁ hw₁)).symm ⟨w₁, hbucket_mem w₁ hw₁⟩).isLt
    have h2 := hoffset_step (parIdx w₁ hw₁) (parIdx w₂ hw₂) hlt
    dsimp only [rank]
    omega
  -- rank is injective on L, hence bijective onto Fin L.card
  let rankFn : L → Fin L.card := fun x => ⟨rank x.val x.property, hrank_lt x.val x.property⟩
  have hrank_inj : Function.Injective rankFn := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    have hval : rank w₁ hw₁ = rank w₂ hw₂ := congrArg Fin.val heq
    rcases lt_trichotomy (parIdx w₁ hw₁).val (parIdx w₂ hw₂).val with hlt | heqj | hgt
    · exact absurd hval (ne_of_lt (hrank_mono w₁ hw₁ w₂ hw₂ hlt))
    · have hj : parIdx w₁ hw₁ = parIdx w₂ hw₂ := Fin.ext heqj
      dsimp only [rank] at hval
      have hsame : ∀ (j₁ j₂ : Fin k) (hb₁ : w₁ ∈ bucket j₁) (hb₂ : w₂ ∈ bucket j₂),
          j₁ = j₂ → offset j₁ + ((eB j₁).symm ⟨w₁, hb₁⟩).val =
            offset j₂ + ((eB j₂).symm ⟨w₂, hb₂⟩).val → w₁ = w₂ := by
        rintro j _ hb₁ hb₂ rfl h
        have hpos : (eB j).symm ⟨w₁, hb₁⟩ = (eB j).symm ⟨w₂, hb₂⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val ((eB j).symm.injective hpos)
      exact Subtype.ext (hsame _ _ _ _ hj hval)
    · exact absurd hval.symm (ne_of_lt (hrank_mono w₂ hw₂ w₁ hw₁ hgt))
  have hrank_surj : Function.Surjective rankFn := by
    have hcard_eq : Fintype.card L = Fintype.card (Fin L.card) := by
      rw [Fintype.card_coe, Fintype.card_fin]
    exact (Fintype.bijective_iff_injective_and_card rankFn).mpr ⟨hrank_inj, hcard_eq⟩ |>.2
  -- Define vertex labeling gVal : V → ℕ
  let gVal : V → ℕ := fun v =>
    if hvU : v ∈ U then (eU.symm ⟨v, hvU⟩).val + 1
    else if hvL : v ∈ L then ((parIdx v hvL).val + 1) + (k + 1 + rank v hvL)
    else 0
  have hgVal_c : gVal c = 0 := by simp [gVal, hcU, hcL]
  have hgVal_U : ∀ u (hu : u ∈ U), gVal u = (eU.symm ⟨u, hu⟩).val + 1 := by
    intro u hu; simp [gVal, hu]
  have hgVal_L : ∀ w (hw : w ∈ L), gVal w = ((parIdx w hw).val + 1) + (k + 1 + rank w hw) := by
    intro w hw
    have hwU : w ∉ U := fun h => Finset.disjoint_left.mp hdisj h hw
    simp [gVal, hwU, hw]
  have hgVal_lt : ∀ v : V, gVal v < 2 * n + 1 := by
    intro v
    rcases hmem_tri v with rfl | hvU | hvL
    · rw [hgVal_c]; omega
    · rw [hgVal_U v hvU]
      have := (eU.symm ⟨v, hvU⟩).isLt
      omega
    · rw [hgVal_L v hvL]
      have h1 := (parIdx v hvL).isLt
      have h2 := hrank_lt v hvL
      omega
  have hgVal_inj : Function.Injective gVal := by
    intro x y heq
    rcases hmem_tri x with rfl | hxU | hxL <;> rcases hmem_tri y with rfl | hyU | hyL
    · rfl
    · rw [hgVal_c, hgVal_U y hyU] at heq; omega
    · rw [hgVal_c, hgVal_L y hyL] at heq; omega
    · rw [hgVal_U x hxU, hgVal_c] at heq; omega
    · rw [hgVal_U x hxU, hgVal_U y hyU] at heq
      have hfin : eU.symm ⟨x, hxU⟩ = eU.symm ⟨y, hyU⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (eU.symm.injective hfin)
    · rw [hgVal_U x hxU, hgVal_L y hyL] at heq
      have := (eU.symm ⟨x, hxU⟩).isLt
      omega
    · rw [hgVal_L x hxL, hgVal_c] at heq; omega
    · rw [hgVal_L x hxL, hgVal_U y hyU] at heq
      have := (eU.symm ⟨y, hyU⟩).isLt
      omega
    · rw [hgVal_L x hxL, hgVal_L y hyL] at heq
      rcases lt_trichotomy (parIdx x hxL).val (parIdx y hyL).val with hlt | heqj | hgt
      · have := hrank_mono x hxL y hyL hlt; omega
      · have hr : rank x hxL = rank y hyL := by omega
        have hsub : (⟨x, hxL⟩ : L) = ⟨y, hyL⟩ := hrank_inj (Fin.ext hr)
        exact congrArg Subtype.val hsub
      · have := hrank_mono y hyL x hxL hgt; omega
  let g : V ↪ Fin (2 * n + 1) :=
    ⟨fun v => ⟨gVal v, hgVal_lt v⟩, fun x y h => hgVal_inj (congrArg Fin.val h)⟩
  refine ⟨g, ?_, ?_⟩
  · -- Every edge difference is at most n
    intro u v huv hlt
    change gVal u < gVal v at hlt
    change gVal v - gVal u ≤ n
    rcases hmem_tri u with rfl | huU | huL <;> rcases hmem_tri v with rfl | hvU | hvL
    · exact absurd huv (T.loopless.irrefl _)
    · rw [hgVal_c, hgVal_U v hvU]
      have := (eU.symm ⟨v, hvU⟩).isLt
      omega
    · have : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩
      exact absurd this (fun h => Finset.disjoint_left.mp hdisj h hvL)
    · rw [hgVal_U u huU, hgVal_c] at hlt; omega
    · exact absurd huv (hno_U u huU v hvU)
    · have hp : par v = u := hpar_eq v hvL u huU huv
      have hidx : (parIdx v hvL).val = (eU.symm ⟨u, huU⟩).val := by
        dsimp only [parIdx]
        congr 2
        exact Subtype.ext hp
      rw [hgVal_U u huU, hgVal_L v hvL, hidx]
      have := hrank_lt v hvL
      omega
    · have : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.symm⟩
      exact absurd this (fun h => Finset.disjoint_left.mp hdisj h huL)
    · rw [hgVal_L u huL, hgVal_U v hvU] at hlt
      have := (eU.symm ⟨v, hvU⟩).isLt
      omega
    · exact absurd huv (hno_L u huL v hvL)
  · -- Every difference d ∈ {1, ..., n} is realized by an edge of T
    intro d
    by_cases hdk : d.val < k
    · let u := (eU ⟨d.val, hdk⟩).val
      have huU : u ∈ U := (eU ⟨d.val, hdk⟩).property
      refine ⟨c, u, (Finset.mem_filter.mp huU).2, ?_⟩
      change gVal c + (d.val + 1) = gVal u
      rw [hgVal_c, hgVal_U u huU]
      have : (eU.symm ⟨u, huU⟩).val = d.val := by
        dsimp only [u]; simp
      omega
    · have hrl : d.val - k < L.card := by omega
      obtain ⟨⟨w, hwL⟩, hrw⟩ := hrank_surj ⟨d.val - k, hrl⟩
      have hrval : rank w hwL = d.val - k := congrArg Fin.val hrw
      let u := par w
      have huU : u ∈ U := hpar_U w hwL
      refine ⟨u, w, hpar_adj w hwL, ?_⟩
      change gVal u + (d.val + 1) = gVal w
      rw [hgVal_U u huU, hgVal_L w hwL, hrval]
      have hidx : (parIdx w hwL).val = (eU.symm ⟨u, huU⟩).val := rfl
      rw [hidx]
      omega

end RingelRadiusTwoProof

theorem OMA.solution : OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1.H1 := by
  intro V _ T hT _ hrad n _ hn
  have : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨c, hdist⟩ := hrad
  obtain ⟨g, hbd, hrho⟩ := RingelRadiusTwoProof.radius_two_rho T hT c hdist n hn
  exact RingelRadiusTwoProof.rho_implies_ringel T n hn g hbd hrho
