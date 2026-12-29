import OMAReductions.R_RingelConjecture_ringel_conjecture_R2_H2_R1_H1_R1

/-!
Proof of RingelConjecture.ringel_conjecture.R2.H2.R1.H1.R1.H1.
Every radius-2 tree T on at most 10 vertices with 6 <= n <= 9 edges is uniquely
determined up to isomorphism by the ascending partition P of n given by the sizes
of its branches around a radius-2 center c. All 78 such partitions for n in {6,7,8,9}
have explicit graceful labelings (verified by kernel decide), and Rosa's cyclic
shift theorem (following @danwahl's reduction) produces the Ringel decomposition
of K_{2n+1}.
-/

namespace RingelSmallRad2

open SimpleGraph Finset
open scoped Classical

private lemma graceful_implies_ringel {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (n : ℕ) (hn : T.edgeSet.ncard = n)
    (g : V ↪ Fin (n + 1))
    (hgrace : ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  let E : Fin (2 * n + 1) ≃ ZMod (2 * n + 1) := ZMod.finEquiv (2 * n + 1)
  let gv : V → ZMod (2 * n + 1) := fun v => ((g v).val : ZMod (2 * n + 1))
  have hgv_inj : Function.Injective gv := by
    intro u v heq
    have hu : (gv u).val = (g u).val := ZMod.val_natCast_of_lt (by have := (g u).isLt; omega)
    have hv : (gv v).val = (g v).val := ZMod.val_natCast_of_lt (by have := (g v).isLt; omega)
    exact g.injective (Fin.ext (by rw [← hu, ← hv, heq]))
  let elen : Sym2 V → ℕ := Sym2.lift ⟨fun u v => if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val,
    fun u v => by
      dsimp only
      by_cases h1 : (g u).val ≤ (g v).val <;> by_cases h2 : (g v).val ≤ (g u).val
      · have : (g u).val = (g v).val := le_antisymm h1 h2
        simp [this]
      · simp [h1, h2]
      · simp [h1, h2]
      · omega⟩
  have helen_mk : ∀ u v : V, elen s(u, v) = if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val :=
    fun _ _ => rfl
  have hcard_ef : T.edgeFinset.card = n := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact hn
  have himg_sub : (Finset.univ : Finset (Fin n)).image (fun d => d.val + 1) ⊆ T.edgeFinset.image elen := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨d, _, rfl⟩ := hx
    obtain ⟨u, v, huv, hdiff⟩ := hgrace d
    refine ⟨s(u, v), mem_edgeFinset.mpr huv, ?_⟩
    rw [helen_mk, if_pos (by omega)]
    omega
  have himg_card : (T.edgeFinset.image elen).card = T.edgeFinset.card := by
    have h1 : (T.edgeFinset.image elen).card ≤ T.edgeFinset.card := Finset.card_image_le
    have h2 : n ≤ (T.edgeFinset.image elen).card := by
      have hc : ((Finset.univ : Finset (Fin n)).image (fun d => d.val + 1)).card = n := by
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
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
      have hori : ∀ a b : V, T.Adj a b → ∃ a' b' : V, s(a, b) = s(a', b') ∧ T.Adj a' b' ∧ (g a').val < (g b').val := by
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
      have hd1_le : d₁ ≤ n := by have := (g b₁).isLt; omega
      have hd2_pos : 1 ≤ d₂ := by omega
      have hd2_le : d₂ ≤ n := by have := (g b₂).isLt; omega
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
      · obtain ⟨u, v, huv, hdiff⟩ := hgrace ⟨d.val - 1, by omega⟩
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
        obtain ⟨u, v, huv, hdiff⟩ := hgrace ⟨d' - 1, by omega⟩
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

def branchEdges (off : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | k :: ks =>
    (0, off) :: ((List.range (k - 1)).map (fun j => (off, off + 1 + j))) ++ branchEdges (off + k) ks

def ringelTable : List ℕ → List ℕ
  | [1, 1, 1, 1, 1, 1] => [0, 1, 2, 3, 4, 5, 6]
  | [1, 1, 1, 1, 2] => [0, 1, 2, 4, 5, 6, 3]
  | [1, 1, 1, 3] => [0, 1, 3, 5, 6, 2, 4]
  | [1, 1, 2, 2] => [0, 1, 5, 4, 2, 6, 3]
  | [1, 1, 4] => [0, 1, 5, 6, 2, 3, 4]
  | [1, 2, 3] => [0, 2, 4, 5, 6, 1, 3]
  | [1, 5] => [0, 3, 6, 1, 2, 4, 5]
  | [2, 2, 2] => [0, 1, 4, 5, 3, 6, 2]
  | [2, 4] => [0, 4, 2, 6, 1, 3, 5]
  | [3, 3] => [0, 3, 4, 5, 6, 1, 2]
  | [6] => [0, 6, 1, 2, 3, 4, 5]
  | [1, 1, 1, 1, 1, 1, 1] => [0, 1, 2, 3, 4, 5, 6, 7]
  | [1, 1, 1, 1, 1, 2] => [0, 1, 2, 4, 5, 7, 6, 3]
  | [1, 1, 1, 1, 3] => [0, 1, 2, 5, 6, 7, 3, 4]
  | [1, 1, 1, 2, 2] => [0, 1, 4, 6, 3, 5, 7, 2]
  | [1, 1, 1, 4] => [0, 1, 5, 7, 6, 2, 3, 4]
  | [1, 1, 2, 3] => [0, 1, 4, 6, 3, 7, 2, 5]
  | [1, 1, 5] => [0, 1, 6, 7, 2, 3, 4, 5]
  | [1, 2, 2, 2] => [0, 1, 5, 2, 6, 4, 7, 3]
  | [1, 2, 4] => [0, 2, 5, 6, 7, 1, 3, 4]
  | [1, 3, 3] => [0, 2, 6, 1, 5, 7, 3, 4]
  | [1, 6] => [0, 7, 6, 1, 2, 3, 4, 5]
  | [2, 2, 3] => [0, 1, 5, 7, 2, 6, 3, 4]
  | [2, 5] => [1, 5, 3, 7, 0, 2, 4, 6]
  | [3, 4] => [1, 4, 5, 6, 7, 0, 2, 3]
  | [7] => [0, 7, 1, 2, 3, 4, 5, 6]
  | [1, 1, 1, 1, 1, 1, 1, 1] => [0, 1, 2, 3, 4, 5, 6, 7, 8]
  | [1, 1, 1, 1, 1, 1, 2] => [0, 1, 2, 3, 5, 6, 7, 8, 4]
  | [1, 1, 1, 1, 1, 3] => [0, 1, 2, 4, 6, 7, 8, 3, 5]
  | [1, 1, 1, 1, 2, 2] => [0, 1, 2, 5, 7, 6, 3, 8, 4]
  | [1, 1, 1, 1, 4] => [0, 1, 2, 6, 7, 8, 3, 4, 5]
  | [1, 1, 1, 2, 3] => [0, 1, 3, 6, 8, 4, 7, 2, 5]
  | [1, 1, 1, 5] => [0, 1, 4, 7, 8, 2, 3, 5, 6]
  | [1, 1, 2, 2, 2] => [0, 1, 6, 3, 5, 7, 2, 8, 4]
  | [1, 1, 2, 4] => [0, 1, 7, 4, 6, 8, 2, 3, 5]
  | [1, 1, 3, 3] => [0, 1, 5, 7, 3, 4, 8, 2, 6]
  | [1, 1, 6] => [0, 1, 7, 8, 2, 3, 4, 5, 6]
  | [1, 2, 2, 3] => [0, 1, 6, 2, 8, 3, 7, 4, 5]
  | [1, 2, 5] => [0, 2, 6, 7, 8, 1, 3, 4, 5]
  | [1, 3, 4] => [0, 2, 7, 1, 6, 8, 3, 4, 5]
  | [1, 7] => [0, 4, 8, 1, 2, 3, 5, 6, 7]
  | [2, 2, 2, 2] => [0, 1, 4, 6, 2, 7, 5, 8, 3]
  | [2, 2, 4] => [0, 1, 5, 7, 4, 8, 2, 3, 6]
  | [2, 3, 3] => [0, 2, 5, 7, 1, 6, 8, 3, 4]
  | [2, 6] => [0, 4, 6, 8, 1, 2, 3, 5, 7]
  | [3, 5] => [0, 4, 5, 7, 8, 1, 2, 3, 6]
  | [4, 4] => [0, 4, 5, 6, 7, 8, 1, 2, 3]
  | [8] => [0, 8, 1, 2, 3, 4, 5, 6, 7]
  | [1, 1, 1, 1, 1, 1, 1, 1, 1] => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  | [1, 1, 1, 1, 1, 1, 1, 2] => [0, 1, 2, 3, 5, 6, 7, 9, 8, 4]
  | [1, 1, 1, 1, 1, 1, 3] => [0, 1, 2, 3, 6, 7, 8, 9, 4, 5]
  | [1, 1, 1, 1, 1, 2, 2] => [0, 1, 2, 5, 7, 9, 6, 3, 8, 4]
  | [1, 1, 1, 1, 1, 4] => [0, 1, 2, 6, 7, 9, 8, 3, 4, 5]
  | [1, 1, 1, 1, 2, 3] => [0, 1, 2, 5, 7, 8, 4, 9, 3, 6]
  | [1, 1, 1, 1, 5] => [0, 1, 2, 7, 8, 9, 3, 4, 5, 6]
  | [1, 1, 1, 2, 2, 2] => [0, 1, 2, 6, 7, 3, 8, 5, 9, 4]
  | [1, 1, 1, 2, 4] => [0, 1, 4, 8, 5, 7, 9, 2, 3, 6]
  | [1, 1, 1, 3, 3] => [0, 1, 3, 7, 8, 2, 6, 9, 4, 5]
  | [1, 1, 1, 6] => [0, 1, 7, 9, 8, 2, 3, 4, 5, 6]
  | [1, 1, 2, 2, 3] => [0, 1, 4, 7, 2, 9, 3, 8, 5, 6]
  | [1, 1, 2, 5] => [0, 1, 5, 8, 4, 9, 2, 3, 6, 7]
  | [1, 1, 3, 4] => [0, 1, 6, 9, 2, 7, 8, 3, 4, 5]
  | [1, 1, 7] => [0, 1, 8, 9, 2, 3, 4, 5, 6, 7]
  | [1, 2, 2, 2, 2] => [0, 1, 4, 6, 7, 2, 8, 5, 9, 3]
  | [1, 2, 2, 4] => [0, 1, 5, 7, 8, 4, 9, 2, 3, 6]
  | [1, 2, 3, 3] => [0, 1, 8, 2, 7, 3, 5, 9, 4, 6]
  | [1, 2, 6] => [0, 2, 7, 8, 9, 1, 3, 4, 5, 6]
  | [1, 3, 5] => [0, 2, 8, 1, 7, 9, 3, 4, 5, 6]
  | [1, 4, 4] => [0, 4, 5, 6, 7, 8, 9, 1, 2, 3]
  | [1, 8] => [0, 9, 8, 1, 2, 3, 4, 5, 6, 7]
  | [2, 2, 2, 3] => [0, 1, 4, 7, 2, 8, 6, 9, 3, 5]
  | [2, 2, 5] => [0, 1, 7, 9, 2, 8, 3, 4, 5, 6]
  | [2, 3, 4] => [0, 1, 6, 8, 4, 5, 9, 2, 3, 7]
  | [2, 7] => [0, 6, 3, 9, 1, 2, 4, 5, 7, 8]
  | [3, 3, 3] => [0, 1, 4, 7, 8, 3, 6, 9, 2, 5]
  | [3, 6] => [1, 5, 6, 8, 9, 0, 2, 3, 4, 7]
  | [4, 5] => [0, 6, 3, 7, 8, 9, 1, 2, 4, 5]
  | [9] => [0, 9, 1, 2, 3, 4, 5, 6, 7, 8]
  | _ => []

def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupNat xs

lemma nodup_of_nodupNat {l : List ℕ} (h : nodupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

def absDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

def checkGracefulPart (P : List ℕ) : Bool :=
  let n := P.sum
  let L := ringelTable P
  let es := branchEdges 1 P
  (L.length == n + 1) &&
  L.all (fun x => decide (x < n + 1)) &&
  nodupNat L &&
  (List.range n).all (fun d =>
    es.any (fun e =>
      decide (e.1 < n + 1) && decide (e.2 < n + 1) &&
      (absDiff (L.getD e.1 0) (L.getD e.2 0) == d + 1)))

def allPartsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, rem, _ => if rem == 0 then [[]] else []
  | fuel + 1, rem, minVal =>
    if rem == 0 then [[]]
    else
      ((List.range (rem + 1)).filter (fun k => decide (minVal ≤ k) && decide (1 ≤ k))).flatMap fun k =>
        (allPartsFuel fuel (rem - k) k).map (fun rest => k :: rest)

private theorem all_parts_graceful :
    ([6, 7, 8, 9].all fun n => (allPartsFuel n n 1).all checkGracefulPart) = true := by
  decide

private lemma length_le_sum {P : List ℕ} (h : ∀ k ∈ P, 1 ≤ k) : P.length ≤ P.sum := by
  induction P with
  | nil => simp
  | cons k ks ih =>
    have hk : 1 ≤ k := h k (by simp)
    have hks : ks.length ≤ ks.sum := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma mem_allPartsFuel : ∀ (fuel : ℕ) (P : List ℕ) (minVal : ℕ),
    P.length ≤ fuel →
    P.Pairwise (· ≤ ·) →
    (∀ k ∈ P, 1 ≤ k) →
    (∀ k ∈ P, minVal ≤ k) →
    P ∈ allPartsFuel fuel P.sum minVal := by
  intro fuel
  induction fuel with
  | zero =>
    intro P minVal hlen _ _ _
    cases P with
    | nil => simp [allPartsFuel]
    | cons k ks => simp at hlen
  | succ f ih =>
    intro P minVal hlen hpw hpos hmin
    cases P with
    | nil => simp [allPartsFuel]
    | cons k ks =>
      have hk1 : 1 ≤ k := hpos k (by simp)
      have hkmin : minVal ≤ k := hmin k (by simp)
      have hsum_ne : (k :: ks).sum ≠ 0 := by simp only [List.sum_cons]; omega
      simp only [allPartsFuel, beq_iff_eq, hsum_ne, ↓reduceIte, List.mem_flatMap,
        List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.mem_map]
      refine ⟨k, ⟨by simp only [List.sum_cons]; omega, hkmin, hk1⟩, ks, ?_, rfl⟩
      have hpw' := List.pairwise_cons.mp hpw
      have hsub : (k :: ks).sum - k = ks.sum := by simp only [List.sum_cons]; omega
      rw [hsub]
      exact ih ks k (by simp only [List.length_cons] at hlen; omega) hpw'.2
        (fun x hx => hpos x (by simp [hx])) hpw'.1

private lemma checkGracefulPart_of_part {P : List ℕ}
    (hpw : P.Pairwise (· ≤ ·))
    (hpos : ∀ k ∈ P, 1 ≤ k)
    (hlo : 6 ≤ P.sum) (hhi : P.sum ≤ 9) :
    checkGracefulPart P = true := by
  have hmem_n : P.sum ∈ ([6, 7, 8, 9] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hmem_P : P ∈ allPartsFuel P.sum P.sum 1 :=
    mem_allPartsFuel P.sum P 1 (length_le_sum hpos) hpw hpos hpos
  have hall := List.all_eq_true.mp all_parts_graceful P.sum hmem_n
  exact List.all_eq_true.mp hall P hmem_P

private lemma branchEdges_adj {V : Type} (T : SimpleGraph V) (c : V) (ch : V → Finset V) :
    ∀ (L pref : List V),
      pref[0]? = some c →
      (∀ a ∈ L, T.Adj c a) →
      (∀ a ∈ L, ∀ b ∈ ch a, T.Adj a b) →
      ∀ e ∈ branchEdges pref.length (L.map fun a => 1 + (ch a).card),
        ∃ u v : V,
          (pref ++ L.flatMap (fun a => a :: (ch a).toList))[e.1]? = some u ∧
          (pref ++ L.flatMap (fun a => a :: (ch a).toList))[e.2]? = some v ∧
          T.Adj u v := by
  intro L
  induction L with
  | nil =>
    intro pref _ _ _ e he
    simp [branchEdges] at he
  | cons a rest ih =>
    intro pref h0 hA hch e he
    have hpref_pos : 0 < pref.length := by
      cases pref with
      | nil => simp at h0
      | cons _ _ => simp
    let tail := rest.flatMap (fun x => x :: (ch x).toList)
    let pref' := pref ++ (a :: (ch a).toList)
    have hfull_eq : pref ++ (a :: rest).flatMap (fun x => x :: (ch x).toList) = pref' ++ tail := by
      simp [pref', tail, List.flatMap_cons, List.append_assoc]
    have hpref'_len : pref'.length = pref.length + (1 + (ch a).card) := by
      simp [pref', Finset.length_toList]
      omega
    have hpref'_0 : pref'[0]? = some c := by
      rw [List.getElem?_append_left hpref_pos]
      exact h0
    have hfull_0 : (pref' ++ tail)[0]? = some c := by
      rw [List.getElem?_append_left (by omega)]
      exact hpref'_0
    have hfull_a : (pref' ++ tail)[pref.length]? = some a := by
      rw [List.getElem?_append_left (by omega)]
      simp only [pref']
      rw [List.getElem?_append_right (le_refl _)]
      simp
    simp only [List.map_cons, branchEdges, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_range] at he
    rw [hfull_eq]
    rcases he with (rfl | ⟨j, hj, rfl⟩) | hrest
    · exact ⟨c, a, hfull_0, hfull_a, hA a (by simp)⟩
    · have hj_lt : j < (ch a).toList.length := by
        rw [Finset.length_toList]; omega
      let b := (ch a).toList[j]'hj_lt
      have hb_mem : b ∈ ch a := Finset.mem_toList.mp (List.getElem_mem hj_lt)
      have hfull_b : (pref' ++ tail)[pref.length + 1 + j]? = some b := by
        rw [List.getElem?_append_left (by omega)]
        simp only [pref']
        rw [List.getElem?_append_right (by omega)]
        have hidx : pref.length + 1 + j - pref.length = j + 1 := by omega
        rw [hidx]
        simp [b]
      exact ⟨a, b, hfull_a, hfull_b, hch a (by simp) b hb_mem⟩
    · rw [← hpref'_len] at hrest
      exact ih pref' hpref'_0
        (fun x hx => hA x (by simp [hx]))
        (fun x hx => hch x (by simp [hx]))
        e hrest

end RingelSmallRad2

theorem OMA.solution : OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro V hfin T hcard htree _ hrad n hn6 hn
  classical
  obtain ⟨c, hdist⟩ := hrad
  let _ : Fintype V := Fintype.ofFinite V
  have hcardV_le : Fintype.card V ≤ 10 := by simpa [Nat.card_eq_fintype_card] using hcard
  have hedge_card : T.edgeFinset.card = n := by
    rw [← hn, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  have hcardV : Fintype.card V = n + 1 := by
    have ht := htree.card_edgeFinset
    omega
  have hn9 : n ≤ 9 := by omega
  let A : Finset V := T.neighborFinset c
  let B : Finset V := (Finset.univ.erase c) \ A
  let ch : V → Finset V := fun a => B.filter (fun b => T.Adj a b)
  have hc_notA : c ∉ A := by simp [A, SimpleGraph.mem_neighborFinset]
  have hc_notB : c ∉ B := by simp [B]
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_sdiff.mp hxB).2 hxA
  have hV_union : insert c (A ∪ B) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true, B,
      Finset.mem_sdiff, Finset.mem_erase]
    by_cases hxc : x = c
    · left; exact hxc
    · right
      by_cases hxA : x ∈ A
      · left; exact hxA
      · right; exact ⟨⟨hxc, trivial⟩, hxA⟩
  have hAB_card : A.card + B.card = n := by
    have h1 : (insert c (A ∪ B)).card = Fintype.card V := by
      rw [hV_union, Finset.card_univ]
    have hc_notAB : c ∉ A ∪ B := by
      simp [hc_notA, hc_notB]
    rw [Finset.card_insert_of_notMem hc_notAB, Finset.card_union_of_disjoint hAB_disj] at h1
    omega
  have hex_parent : ∀ b ∈ B, ∃ a ∈ A, T.Adj a b := by
    intro b hb
    have hbc : b ≠ c := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1
    have hncb : ¬ T.Adj c b := by
      intro hcb
      exact (Finset.mem_sdiff.mp hb).2 ((SimpleGraph.mem_neighborFinset T c b).mpr hcb)
    obtain ⟨w, hwlen⟩ := (htree.1 c b).exists_walk_length_eq_dist
    have hle2 : w.length ≤ 2 := by rw [hwlen]; exact hdist b
    cases w with
    | nil => exact (hbc rfl).elim
    | @cons _ a _ hca w1 =>
      cases w1 with
      | nil => exact (hncb hca).elim
      | @cons _ d _ had w2 =>
        cases w2 with
        | nil =>
          exact ⟨a, (SimpleGraph.mem_neighborFinset T c a).mpr hca, had⟩
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hle2
          omega
  have huniq_parent : ∀ b ∈ B, ∀ a₁ ∈ A, ∀ a₂ ∈ A, T.Adj a₁ b → T.Adj a₂ b → a₁ = a₂ := by
    intro b hb a₁ ha₁ a₂ ha₂ h1b h2b
    have hca1 : T.Adj c a₁ := (SimpleGraph.mem_neighborFinset T c a₁).mp ha₁
    have hca2 : T.Adj c a₂ := (SimpleGraph.mem_neighborFinset T c a₂).mp ha₂
    have hbc : c ≠ b := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1.symm
    have h1_path : (SimpleGraph.Walk.cons hca1 (SimpleGraph.Walk.cons h1b SimpleGraph.Walk.nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        T.ne_of_adj hca1, T.ne_of_adj h1b, hbc]
    have h2_path : (SimpleGraph.Walk.cons hca2 (SimpleGraph.Walk.cons h2b SimpleGraph.Walk.nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        T.ne_of_adj hca2, T.ne_of_adj h2b, hbc]
    have heq := (htree.existsUnique_path c b).unique h1_path h2_path
    have hsupp := congrArg SimpleGraph.Walk.support heq
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.cons.injEq] at hsupp
    exact hsupp.2.1
  have hB_eq : B = A.biUnion ch := by
    ext b
    simp only [Finset.mem_biUnion, ch, Finset.mem_filter]
    constructor
    · intro hb
      obtain ⟨a, ha, hab⟩ := hex_parent b hb
      exact ⟨a, ha, hb, hab⟩
    · rintro ⟨_, _, hb, _⟩
      exact hb
  have hch_disj : Set.PairwiseDisjoint (A : Set V) ch := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb1 hb2
    have hbB : b ∈ B := (Finset.mem_filter.mp hb1).1
    have h1 : T.Adj a₁ b := (Finset.mem_filter.mp hb1).2
    have h2 : T.Adj a₂ b := (Finset.mem_filter.mp hb2).2
    exact hne (huniq_parent b hbB a₁ ha₁ a₂ ha₂ h1 h2)
  have hB_card : B.card = A.sum (fun a => (ch a).card) := by
    rw [hB_eq, Finset.card_biUnion hch_disj]
  let sz : V → ℕ := fun a => 1 + (ch a).card
  let leSz : V → V → Bool := fun x y => decide (sz x ≤ sz y)
  let L_A : List V := A.toList.mergeSort leSz
  have hLA_perm : L_A.Perm A.toList := List.mergeSort_perm A.toList leSz
  have hLA_nodup : L_A.Nodup := hLA_perm.nodup_iff.mpr (Finset.nodup_toList A)
  have hLA_mem : ∀ a, a ∈ L_A ↔ a ∈ A := by
    intro a
    rw [hLA_perm.mem_iff, Finset.mem_toList]
  have hLA_pw : L_A.Pairwise (fun x y => sz x ≤ sz y) := by
    have hpw := List.pairwise_mergeSort (le := leSz)
      (by intro x y z hxy hyz; simp only [leSz, decide_eq_true_eq] at *; omega)
      (by intro x y; simp only [leSz, Bool.or_eq_true, decide_eq_true_eq]; omega)
      A.toList
    exact hpw.imp (fun {x y} h => by simpa [leSz] using h)
  let P : List ℕ := L_A.map sz
  have hP_pw : P.Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact hLA_pw
  have hP_pos : ∀ k ∈ P, 1 ≤ k := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨a, _, rfl⟩
    dsimp only [sz]; omega
  have hP_sum : P.sum = n := by
    have h1 : P.sum = (A.toList.map sz).sum := (hLA_perm.map sz).sum_eq
    have h2 : (A.toList.map sz).sum = A.sum sz := by
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    have h3 : A.sum sz = A.card + A.sum (fun a => (ch a).card) := by
      simp only [sz, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hchk : RingelSmallRad2.checkGracefulPart P = true :=
    RingelSmallRad2.checkGracefulPart_of_part hP_pw hP_pos (by omega) (by omega)
  let verts : List V := c :: L_A.flatMap (fun a => a :: (ch a).toList)
  have hverts_len : verts.length = n + 1 := by
    simp only [verts, List.length_cons, List.length_flatMap]
    have hmap : L_A.map (fun a => (ch a).toList.length + 1) = P := by
      congr 1; ext a; simp [sz, Finset.length_toList]; omega
    rw [hmap, hP_sum]
  have hverts_nodup : verts.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hc_mem
      rw [List.mem_flatMap] at hc_mem
      rcases hc_mem with ⟨a, ha, hc_in⟩
      simp only [List.mem_cons, Finset.mem_toList] at hc_in
      rcases hc_in with rfl | hcb
      · exact hc_notA ((hLA_mem c).mp ha)
      · exact hc_notB (Finset.mem_filter.mp hcb).1
    · rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro a ha
        rw [List.nodup_cons]
        refine ⟨?_, Finset.nodup_toList (ch a)⟩
        intro ha_ch
        have haA : a ∈ A := (hLA_mem a).mp ha
        have haB : a ∈ B := (Finset.mem_filter.mp (Finset.mem_toList.mp ha_ch)).1
        exact Finset.disjoint_left.mp hAB_disj haA haB
      · refine hLA_nodup.imp_of_mem (fun {a₁ a₂} ha₁ ha₂ hne => ?_)
        dsimp only [Function.onFun]
        rw [List.disjoint_iff_ne]
        intro x hx1 y hy2 hxy
        subst hxy
        have ha₁A : a₁ ∈ A := (hLA_mem a₁).mp ha₁
        have ha₂A : a₂ ∈ A := (hLA_mem a₂).mp ha₂
        simp only [List.mem_cons, Finset.mem_toList] at hx1 hy2
        rcases hx1 with rfl | hxB1
        · rcases hy2 with rfl | hxB2
          · exact hne rfl
          · exact Finset.disjoint_left.mp hAB_disj ha₁A (Finset.mem_filter.mp hxB2).1
        · rcases hy2 with rfl | hxB2
          · exact Finset.disjoint_left.mp hAB_disj ha₂A (Finset.mem_filter.mp hxB1).1
          · exact Finset.disjoint_left.mp (hch_disj ha₁A ha₂A hne) hxB1 hxB2
  let ψ_to : Fin (n + 1) → V := fun i => verts[i.val]'(by omega)
  have hψ_inj : Function.Injective ψ_to := by
    intro i j hij
    have := (List.Nodup.getElem_inj_iff hverts_nodup).mp hij
    exact Fin.ext this
  have hψ_bij : Function.Bijective ψ_to := by
    have hcard_eq : Fintype.card (Fin (n + 1)) = Fintype.card V := by
      rw [Fintype.card_fin, hcardV]
    exact (Fintype.bijective_iff_injective_and_card ψ_to).mpr ⟨hψ_inj, hcard_eq⟩
  let ψ : Fin (n + 1) ≃ V := Equiv.ofBijective ψ_to hψ_bij
  have hψ_apply : ∀ (i : ℕ) (hi : i < n + 1), ψ ⟨i, hi⟩ = verts[i]'(by omega) := fun _ _ => rfl
  let lbl : List ℕ := RingelSmallRad2.ringelTable P
  simp only [RingelSmallRad2.checkGracefulPart, hP_sum, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hlbl_len0, hlbl_lt0⟩, hlbl_nodup_b⟩, hdiffs⟩
  have hlbl_len : lbl.length = n + 1 := hlbl_len0
  have hlbl_lt : ∀ x ∈ lbl, x < n + 1 := hlbl_lt0
  have hlbl_nodup : lbl.Nodup := RingelSmallRad2.nodup_of_nodupNat hlbl_nodup_b
  let g_fn : V → Fin (n + 1) := fun v =>
    ⟨lbl[(ψ.symm v).val]'(by omega),
      hlbl_lt _ (List.getElem_mem (by omega))⟩
  have hg_inj : Function.Injective g_fn := by
    intro u v huv
    have hval : lbl[(ψ.symm u).val]'(by omega) = lbl[(ψ.symm v).val]'(by omega) :=
      congrArg Fin.val huv
    have hidx : (ψ.symm u).val = (ψ.symm v).val :=
      (List.Nodup.getElem_inj_iff hlbl_nodup).mp hval
    exact ψ.symm.injective (Fin.ext hidx)
  let g : V ↪ Fin (n + 1) := ⟨g_fn, hg_inj⟩
  have hgrace : ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val := by
    intro d
    have hd_ex := hdiffs d.val (List.mem_range.mpr d.isLt)
    rw [List.any_eq_true] at hd_ex
    rcases hd_ex with ⟨e, he_mem, he_ok⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he_ok
    rcases he_ok with ⟨⟨he1, he2⟩, hdiff_eq0⟩
    have hdiff_eq : RingelSmallRad2.absDiff (lbl.getD e.1 0) (lbl.getD e.2 0) = d.val + 1 := hdiff_eq0
    have hedge := RingelSmallRad2.branchEdges_adj T c ch L_A [c] (by simp)
      (fun a ha => (SimpleGraph.mem_neighborFinset T c a).mp ((hLA_mem a).mp ha))
      (fun a _ b hb => (Finset.mem_filter.mp hb).2)
      e he_mem
    rcases hedge with ⟨u, v, hu_get, hv_get, huv_adj⟩
    change verts[e.1]? = some u at hu_get
    change verts[e.2]? = some v at hv_get
    have hu_eq : u = ψ ⟨e.1, he1⟩ := by
      rw [hψ_apply]
      have hget : verts[e.1]? = some (verts[e.1]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      rw [hget] at hu_get
      exact (Option.some.inj hu_get).symm
    have hv_eq : v = ψ ⟨e.2, he2⟩ := by
      rw [hψ_apply]
      have hget : verts[e.2]? = some (verts[e.2]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      rw [hget] at hv_get
      exact (Option.some.inj hv_get).symm
    have hgu : (g u).val = lbl.getD e.1 0 := by
      rw [hu_eq]
      dsimp only [g, Function.Embedding.coeFn_mk, g_fn]
      simp only [Equiv.symm_apply_apply, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : e.1 < lbl.length)]
      rfl
    have hgv : (g v).val = lbl.getD e.2 0 := by
      rw [hv_eq]
      dsimp only [g, Function.Embedding.coeFn_mk, g_fn]
      simp only [Equiv.symm_apply_apply, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : e.2 < lbl.length)]
      rfl
    dsimp only [RingelSmallRad2.absDiff] at hdiff_eq
    by_cases hle : lbl.getD e.1 0 ≤ lbl.getD e.2 0
    · rw [if_pos hle] at hdiff_eq
      exact ⟨u, v, huv_adj, by omega⟩
    · rw [if_neg hle] at hdiff_eq
      exact ⟨v, u, huv_adj.symm, by omega⟩
  exact RingelSmallRad2.graceful_implies_ringel T n hn g hgrace
