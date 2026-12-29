import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1` (`n = 13`, `n_4 ∈ {7, 8}`)

Analytically closes `n_4 = 8, n_3 = 0` (`|L_3| = 8`), `n_4 = 7, n_3 = 0` (`|L_3| = 7`),
and `n_4 = 7, n_3 = 1` (`|L_3| = 8`, all three subcases: disjoint `(4, 3)`, disjoint `(4, 4)`,
and 8-clique) via a reusable algebraic `k`-coloring + balanced dynamic pre-covering +
extremal 1-edge-swap engine (`E19H44Core`), exported for child sub-leaves.

Splits the remaining `n_4 ∈ {7, 8}` cases into two disjoint sub-leaves (both preserving
`hMcore`, `12 ≤ |W|`, `max|b| ≤ 4`, and no `3x4` disjoint):
- `H1`: `n_4 = 8`, `9 ≤ |L_3| ≤ 10` (`n_3 ∈ {1, 2}`), `33 ≤ |L| ≤ 36`;
- `H2`: `n_4 = 7`, `9 ≤ |L_3| ≤ 12` (`n_3 ∈ {2, 3, 4, 5}`), `33 ≤ |L| ≤ 39`.
-/

section

open Finset
open scoped Classical

namespace E19H44Tutte

private lemma exists_walk_of_rtg {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

private lemma card_oddComp_parity {W : Type*} [Fintype W] (G : SimpleGraph W) (U : Set W)
    (heven : Even (Fintype.card W)) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard % 2 = U.ncard % 2 := by
  have hodd := SimpleGraph.odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts U).coe)
  have hcard_verts : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Fintype.card W := by
    rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
    have hdisj : Disjoint (Set.univ \ U) U := disjoint_sdiff_self_left
    have hunion : (Set.univ \ U) ∪ U = (Set.univ : Set W) := Set.sdiff_union_of_subset (Set.subset_univ U)
    have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card] at hadd
    exact hadd.symm
  rcases heven with ⟨m, hm⟩
  by_cases ho : Odd ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
  · have ho2 := hodd.mp ho
    rcases ho with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩
    omega
  · have he1 : Even ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard := Nat.not_odd_iff_even.mp ho
    have he2 : Even (Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts) :=
      Nat.not_odd_iff_even.mp (fun h => ho (hodd.mpr h))
    rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩
    omega

/-- **Tutte's `d`-deficiency `T`-covering theorem**:
If for every `S : Finset V`, the number of odd connected components of `G - S` whose vertices
all lie in `T` is at most `S.card + d`, then `G` has a matching leaving at most `d` vertices
of `T` uncovered. -/
private theorem tutte_cover_with_deficiency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (d : ℕ)
    (htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (T.filter (fun v => v ∉ M.verts)).card ≤ d := by
  let N := Fintype.card V
  let D := N + 2 + d % 2
  let W := V ⊕ (Fin d ⊕ Fin D)
  have hW_card : Fintype.card W = N + (d + D) := by
    simp [W, N, D, Fintype.card_sum, Fintype.card_fin]
  have hW_even : Even (Fintype.card W) := by
    rw [hW_card]
    refine ⟨N + d / 2 + d % 2 + 1, ?_⟩
    dsimp only [D]; omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => a ≠ b
      | Sum.inr (Sum.inl _), _ => True
      | _, Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => a ≠ b
      | Sum.inl u, Sum.inr (Sum.inr _) => u ∉ T
      | Sum.inr (Sum.inr _), Sum.inl u => u ∉ T
    symm := ⟨by
      rintro (u | (a | a)) (v | (b | b)) h
      · exact G.adj_symm h
      · trivial
      · exact h
      · trivial
      · exact h.symm
      · trivial
      · exact h
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (u | (a | a)) h
      · exact G.loopless.irrefl u h
      · exact h rfl
      · exact h rfl⟩
  }
  have hno_viol : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set H := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    have hpar : H.oddComponents.ncard % 2 = U.ncard % 2 := card_oddComp_parity Gaux U hW_even
    by_cases hmiss_d : ∃ i : Fin d, Sum.inr (Sum.inl i) ∉ U
    · obtain ⟨i, hi⟩ := hmiss_d
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr (Sum.inl i), by rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]; exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, H.connectedComponentMk x = H.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr (Sum.inl i))
          rcases hx : x.1 with u | (a | a)
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
          · trivial
      have hsub : H.oddComponents ⊆ {H.connectedComponentMk w0} := by
        intro c hc
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = H.connectedComponentMk x := ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard ≤ ({H.connectedComponentMk w0} : Set H.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      omega
    · push Not at hmiss_d
      let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ U)
      have hU_ge : S.card + d ≤ U.ncard := by
        let A : Set W := (Sum.inl '' (S : Set V)) ∪ ((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ)
        have hAU : A ⊆ U := by
          rintro x (⟨v, hv, rfl⟩ | ⟨i, _, rfl⟩)
          · exact (Finset.mem_filter.mp hv).2
          · exact hmiss_d i
        have hdisj : Disjoint ((Sum.inl '' (S : Set V)) : Set W) (((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) : Set W) := by
          rw [Set.disjoint_left]
          rintro _ ⟨v, _, rfl⟩ ⟨i, _, h⟩; cases h
        have hcardA : A.ncard = S.card + d := by
          rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
          rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
          rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inl.inj (Sum.inr.inj h)), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [← hcardA]
        exact Set.ncard_le_ncard hAU (Set.toFinite _)
      by_cases hmiss_D : ∃ j : Fin D, Sum.inr (Sum.inr j) ∉ U
      · obtain ⟨j0, hj0⟩ := hmiss_D
        let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          ⟨Sum.inr (Sum.inr j0), by rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]; exact ⟨trivial, hj0⟩⟩
        let c0 : H.ConnectedComponent := H.connectedComponentMk w0
        have hnonT_in_c0 : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
            (∃ u : V, x.1 = Sum.inl u ∧ u ∈ T) ∨ H.connectedComponentMk x = c0 := by
          intro x
          rcases hx : x.1 with u | (a | a)
          · by_cases huT : u ∈ T
            · exact Or.inl ⟨u, rfl, huT⟩
            · right
              apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact huT
          · exfalso; exact x.2.2 (hx ▸ hmiss_d a)
          · right
            by_cases hja : a = j0
            · have : x = w0 := Subtype.ext (by rw [hx, hja])
              rw [this]
            · apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact hja
        let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
        have hc_in_T : ∀ c ∈ H.oddComponents, c ≠ c0 →
            ∀ x ∈ c.supp, ∃ u : V, x.1 = Sum.inl u ∧ u ∈ T ∧ u ∉ S := by
          intro c _ hne x hx
          have hcx : H.connectedComponentMk x = c := (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
          rcases hnonT_in_c0 x with ⟨u, hxu, huT⟩ | hxc0
          · refine ⟨u, hxu, huT, ?_⟩
            intro huS
            exact x.2.2 (hxu ▸ (Finset.mem_filter.mp huS).2)
          · exact (hne (hcx.symm.trans hxc0)).elim
        let emb : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts → ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          fun u => ⟨Sum.inl u.1, ⟨trivial, fun hu => u.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩⟩
        have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
        have hlift_reach : ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
            GS.Reachable u v → H.Reachable (emb u) (emb v) := by
          intro u v ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hadj _ ih =>
            refine (SimpleGraph.Adj.reachable ?_).trans ih
            have hg : G.Adj a.1 b.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
            exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, (emb a).2.2, by simp, (emb b).2.2, hg⟩)
        have hproj_walk : ∀ (c : H.ConnectedComponent), c ∈ H.oddComponents → c ≠ c0 →
            ∀ (x y : ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
              H.Walk x y → x ∈ c.supp →
              ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
                x = emb u → y = emb v → GS.Reachable u v := by
          intro c hc hne x y w
          induction w with
          | nil =>
            intro _ u v hxu hyv
            have : u = v := hemb_inj (hxu.symm.trans hyv)
            subst this; exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hadj w' ih =>
            intro hx₁ u v hxu hyv
            have hx₂ : x₂ ∈ c.supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj).symm).trans hx₁
            obtain ⟨z, hx₂z, _, hzS⟩ := hc_in_T c hc hne x₂ hx₂
            let zv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨z, ⟨trivial, hzS⟩⟩
            have hx₂eq : x₂ = emb zv := Subtype.ext hx₂z
            have hstep : GS.Adj u zv := by
              have hgaux : Gaux.Adj x₁.1 x₂.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
              rw [hxu, hx₂eq] at hgaux
              exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, u.2.2, by simp, zv.2.2, hgaux⟩)
            exact (SimpleGraph.Adj.reachable hstep).trans (ih hx₂ zv v hx₂eq hyv)
        let goodGS : Set GS.ConnectedComponent := {c' ∈ GS.oddComponents | ∀ y ∈ c'.supp, y.1 ∈ T}
        have hmap : ∀ c ∈ H.oddComponents \ {c0}, ∃ c' ∈ goodGS,
            ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, u ∈ c'.supp ↔ emb u ∈ c.supp := by
          intro c hc
          obtain ⟨hc_odd, hc_ne⟩ := hc
          have hne0 : c ≠ c0 := fun h => hc_ne (Set.mem_singleton_iff.mpr h)
          obtain ⟨x0, hx0⟩ := c.nonempty_supp
          obtain ⟨u0, hxu0, _, hu0S⟩ := hc_in_T c hc_odd hne0 x0 hx0
          let u0v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u0, ⟨trivial, hu0S⟩⟩
          have hx0eq : x0 = emb u0v := Subtype.ext hxu0
          let c' : GS.ConnectedComponent := GS.connectedComponentMk u0v
          have hiff : ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, u ∈ c'.supp ↔ emb u ∈ c.supp := by
            intro u
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
            have hc_eq : H.connectedComponentMk x0 = c := (SimpleGraph.ConnectedComponent.mem_supp_iff c x0).mp hx0
            constructor
            · intro h
              have hr : GS.Reachable u0v u := (SimpleGraph.ConnectedComponent.eq.mp h).symm
              have hhr := hlift_reach u0v u hr
              rw [← hx0eq] at hhr
              exact (SimpleGraph.ConnectedComponent.eq.mpr hhr.symm).trans hc_eq
            · intro h
              have hhr : H.Reachable x0 (emb u) := SimpleGraph.ConnectedComponent.eq.mp (hc_eq.trans h.symm)
              obtain ⟨w⟩ := hhr
              have hr := hproj_walk c hc_odd hne0 x0 (emb u) w hx0 u0v u hx0eq rfl
              exact SimpleGraph.ConnectedComponent.eq.mpr hr.symm
          have hsupp_eq_card : c'.supp.ncard = c.supp.ncard := by
            have himg : emb '' c'.supp = c.supp := by
              ext y
              constructor
              · rintro ⟨u, hu, rfl⟩; exact (hiff u).mp hu
              · intro hy
                obtain ⟨v, hyv, _, hvS⟩ := hc_in_T c hc_odd hne0 y hy
                let vv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨v, ⟨trivial, hvS⟩⟩
                have hyeq : emb vv = y := Subtype.ext hyv.symm
                exact ⟨vv, (hiff vv).mpr (hyeq.symm ▸ hy), hyeq⟩
            rw [← himg, Set.ncard_image_of_injective _ hemb_inj]
          refine ⟨c', ⟨?_, ?_⟩, hiff⟩
          · change Odd c'.supp.ncard; rw [hsupp_eq_card]; exact hc_odd
          · intro u hu
            obtain ⟨v, hveq, hvT, _⟩ := hc_in_T c hc_odd hne0 (emb u) ((hiff u).mp hu)
            have : u.1 = v := Sum.inl.inj hveq
            exact this ▸ hvT
        let φ : ↑(H.oddComponents \ {c0}) → ↑goodGS := fun c => ⟨(hmap c.1 c.2).choose, (hmap c.1 c.2).choose_spec.1⟩
        have hφ_inj : Function.Injective φ := by
          intro c1 c2 h12
          apply Subtype.ext
          have hiff1 := (hmap c1.1 c1.2).choose_spec.2
          have hiff2 := (hmap c2.1 c2.2).choose_spec.2
          have hceq : (hmap c1.1 c1.2).choose = (hmap c2.1 c2.2).choose := congrArg Subtype.val h12
          obtain ⟨u, hu⟩ := (hmap c1.1 c1.2).choose.nonempty_supp
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c1.1 _).mp ((hiff1 u).mp hu)
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c2.1 _).mp ((hiff2 u).mp (hceq ▸ hu))
          exact h1.symm.trans h2
        have hdiff_le : (H.oddComponents \ {c0}).ncard ≤ goodGS.ncard := by
          simpa [Set.ncard_eq_toFinset_card', Nat.card_coe_set_eq] using
            (Nat.card_le_card_of_injective φ hφ_inj)
        have htot_le : H.oddComponents.ncard ≤ (H.oddComponents \ {c0}).ncard + 1 := by
          have hsub : H.oddComponents ⊆ (H.oddComponents \ {c0}) ∪ {c0} := fun x hx =>
            by by_cases h : x = c0 <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩]
          calc H.oddComponents.ncard
              ≤ ((H.oddComponents \ {c0}) ∪ {c0}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ (H.oddComponents \ {c0}).ncard + ({c0} : Set H.ConnectedComponent).ncard := Set.ncard_union_le _ _
            _ = (H.oddComponents \ {c0}).ncard + 1 := by rw [Set.ncard_singleton]
        have hgs_bd : goodGS.ncard ≤ S.card + d := htutte S
        omega
      · push Not at hmiss_D
        have hUD : D ≤ U.ncard := by
          let B : Set W := (fun j : Fin D => Sum.inr (Sum.inr j)) '' Set.univ
          have hBU : B ⊆ U := by rintro _ ⟨j, _, rfl⟩; exact hmiss_D j
          have hBcard : B.ncard = D := by
            rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inr.inj (Sum.inr.inj h)),
                Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
          rw [← hBcard]
          exact Set.ncard_le_ncard hBU (Set.toFinite _)
        have hHleN : Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts ≤ N := by
          have hexV : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, ∃ u : V, x.1 = Sum.inl u := by
            intro x
            rcases hx : x.1 with u | (a | j)
            · exact ⟨u, rfl⟩
            · exact (x.2.2 (hx ▸ hmiss_d a)).elim
            · exact (x.2.2 (hx ▸ hmiss_D j)).elim
          let proj : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → V := fun x => (hexV x).choose
          have hinj : Function.Injective proj := fun x y hxy =>
            Subtype.ext ((hexV x).choose_spec.trans ((congrArg Sum.inl hxy).trans (hexV y).choose_spec.symm))
          simpa [N, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective proj hinj
        have hcomp_le : H.oddComponents.ncard ≤ Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts := by
          let pick : H.oddComponents → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun c => c.1.nonempty_supp.some
          have hinj : Function.Injective pick := by
            intro c1 c2 heq
            apply Subtype.ext
            have h1 : H.connectedComponentMk (pick c1) = c1.1 :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff c1.1 _).mp c1.1.nonempty_supp.some_mem
            have h2 : H.connectedComponentMk (pick c2) = c2.1 :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff c2.1 _).mp c2.1.nonempty_supp.some_mem
            rw [← h1, heq, h2]
          simpa [Set.ncard_eq_toFinset_card', Nat.card_coe_set_eq] using
            (Nat.card_le_card_of_injective pick hinj)
        have hND : N ≤ D := by dsimp [D]; omega
        omega
  obtain ⟨Maux, hMaux⟩ := SimpleGraph.tutte.mpr hno_viol
  let M : G.Subgraph := {
    verts := {u : V | ∃ v : V, Maux.Adj (Sum.inl u) (Sum.inl v)}
    Adj := fun u v => Maux.Adj (Sum.inl u) (Sum.inl v)
    adj_sub := fun {u v} hadj => hadj.adj_sub
    edge_vert := fun {u v} hadj => ⟨v, hadj⟩
    symm := ⟨fun _ _ hadj => Maux.adj_symm hadj⟩
  }
  have hMmatch : M.IsMatching := by
    intro u ⟨v, huv⟩
    refine ⟨v, huv, fun w huw => ?_⟩
    exact Sum.inl.inj (hMaux.1.eq_of_adj_left huw huv)
  have huncov : (T.filter (fun v => v ∉ M.verts)).card ≤ d := by
    have hmatch_d : ∀ v ∈ T.filter (fun v => v ∉ M.verts), ∃ i : Fin d, Maux.Adj (Sum.inl v) (Sum.inr (Sum.inl i)) := by
      intro v hv
      obtain ⟨hvT, hvM⟩ := Finset.mem_filter.mp hv
      obtain ⟨w, hvw, _⟩ := hMaux.1 (hMaux.2 (Sum.inl v))
      rcases hw : w with u | (i | j)
      · rw [hw] at hvw; exact (hvM ⟨u, hvw⟩).elim
      · rw [hw] at hvw; exact ⟨i, hvw⟩
      · rw [hw] at hvw
        have hadj : Gaux.Adj (Sum.inl v) (Sum.inr (Sum.inr j)) := hvw.adj_sub
        exact (hadj hvT).elim
    let f : {v : V // v ∈ T.filter (fun v => v ∉ M.verts)} → Fin d :=
      fun x => (hmatch_d x.1 x.2).choose
    have hfinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have hx := (hmatch_d x.1 x.2).choose_spec
      have hy := (hmatch_d y.1 y.2).choose_spec
      change Maux.Adj (Sum.inl x.1) (Sum.inr (Sum.inl (f x))) at hx
      change Maux.Adj (Sum.inl y.1) (Sum.inr (Sum.inl (f y))) at hy
      rw [hxy] at hx
      exact Sum.inl.inj (hMaux.1.eq_of_adj_right hx hy)
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  refine ⟨M, hMmatch, ?_⟩
  convert huncov

/-- **Small-target Tutte covering (`d = 0`)**:
If every vertex `v ∈ T` has degree at least `|T|` in `G`, then `G` has a matching covering all of `T`. -/
private theorem small_T_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (hdeg : ∀ v ∈ T, T.card ≤ G.degree v) :
    ∃ M : G.Subgraph, M.IsMatching ∧ ∀ v ∈ T, v ∈ M.verts := by
  have hcov : ∃ M : G.Subgraph, M.IsMatching ∧ (T.filter (fun v => v ∉ M.verts)).card ≤ 0 := by
    refine tutte_cover_with_deficiency G T 0 fun S => ?_
    intro GS
    rw [add_zero]
    let bad : Finset GS.ConnectedComponent :=
      (Finset.univ : Finset GS.ConnectedComponent).filter
        (fun c => Odd c.supp.ncard ∧ ∀ x ∈ c.supp, x.1 ∈ T)
    have hr_eq : ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard = bad.card := by
      rw [← Set.ncard_coe_finset bad]
      congr 1; ext c; simp [bad, SimpleGraph.oddComponents]
    rw [hr_eq]
    by_contra hgt
    have hr1 : S.card + 1 ≤ bad.card := by omega
    have hbad_ne : bad.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c₀, hc₀⟩ := hbad_ne
    obtain ⟨_, _, hc₀T⟩ := Finset.mem_filter.mp hc₀
    obtain ⟨x₀, hx₀⟩ := c₀.nonempty_supp
    have hx₀T : x₀.1 ∈ T := hc₀T x₀ hx₀
    have hdx₀ : T.card ≤ G.degree x₀.1 := hdeg x₀.1 hx₀T
    -- Upper bound: G.degree x₀.1 + 1 ≤ c₀.supp.ncard + S.card
    let cVerts : Finset V := Finset.univ.filter (fun v =>
      ∃ hv : v ∉ (S : Set V),
        (⟨v, ⟨trivial, hv⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈ c₀.supp)
    have hcVerts_le : cVerts.card ≤ c₀.supp.ncard := by
      let f : {v : V // v ∈ cVerts} → ↑c₀.supp := fun v =>
        let h := (Finset.mem_filter.mp v.2).2
        ⟨⟨v.1, ⟨trivial, h.choose⟩⟩, h.choose_spec⟩
      have hinj : Function.Injective f := fun a b hab =>
        Subtype.ext (congrArg (fun z => z.1.1) hab)
      have h1 := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
      exact h1
    have hsub : insert x₀.1 (G.neighborFinset x₀.1) ⊆ cVerts ∪ S := by
      intro v hv
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hv
      rw [Finset.mem_union]
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · left
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hvS, ?_⟩
        rcases hv with rfl | hadj
        · exact hx₀
        · have hadjGS : GS.Adj x₀ ⟨v, ⟨trivial, hvS⟩⟩ :=
            SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x₀.2.2, by simp, hvS, hadj⟩)
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀ ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr
            (SimpleGraph.Adj.reachable hadjGS).symm).trans hx₀
    have hdeg_ub : G.degree x₀.1 + 1 ≤ c₀.supp.ncard + S.card := by
      have hcard_ins : (insert x₀.1 (G.neighborFinset x₀.1)).card = G.degree x₀.1 + 1 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x₀.1),
          SimpleGraph.card_neighborFinset_eq_degree]
      have hle := Finset.card_le_card hsub
      rw [hcard_ins] at hle
      have hun := Finset.card_union_le cVerts S
      omega
    -- Sum of |c.supp| over c ∈ bad is at most T.card
    have hsum_le_T : ∑ c ∈ bad, c.supp.ncard ≤ T.card := by
      let allC : Finset ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts :=
        bad.biUnion (fun c => c.supp.toFinset)
      have hdisj : (bad : Set GS.ConnectedComponent).PairwiseDisjoint
          (fun c => c.supp.toFinset) := by
        intro c₁ _ c₂ _ hne
        exact Set.disjoint_toFinset.mpr
          (SimpleGraph.pairwise_disjoint_supp_connectedComponent GS hne)
      have hcard_allC : allC.card = ∑ c ∈ bad, c.supp.ncard := by
        rw [Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Set.ncard_eq_toFinset_card']
      have hle : allC.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
        · intro x hx
          obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_filter.mp hc).2.2 x (Set.mem_toFinset.mp hxc)
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
      omega
    -- Every c ∈ bad has c.supp.ncard ≥ 1
    have hge1 : ∀ c ∈ bad, 1 ≤ c.supp.ncard := by
      intro c _
      obtain ⟨x, hx⟩ := c.nonempty_supp
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
    have hsplit : ∑ c ∈ bad, c.supp.ncard =
        c₀.supp.ncard + ∑ c ∈ bad.erase c₀, c.supp.ncard := by
      rw [← Finset.add_sum_erase _ _ hc₀]
    have hrest : bad.card - 1 ≤ ∑ c ∈ bad.erase c₀, c.supp.ncard := by
      calc bad.card - 1 = (bad.erase c₀).card := (Finset.card_erase_of_mem hc₀).symm
        _ = ∑ _c ∈ bad.erase c₀, 1 := by simp
        _ ≤ ∑ c ∈ bad.erase c₀, c.supp.ncard :=
            Finset.sum_le_sum fun c hc => hge1 c (Finset.mem_of_mem_erase hc)
    omega
  obtain ⟨M, hM, h0⟩ := hcov
  refine ⟨M, hM, fun v hv => ?_⟩
  by_contra hnot
  have hpos : 0 < (T.filter (fun u => u ∉ M.verts)).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hnot⟩⟩
  omega

end E19H44Tutte

namespace E19H44Core

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

/-- Pair-counting identity on `Fin 13` when every block has size `2`, `3`, or `4`:
`3 * |L_4| + 2 * |L_3| + |L| = 78`. -/
private lemma count_4_3_eq_78 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) :
    3 * (L.filter fun b => b.card = 4).card +
      2 * (L.filter fun b => 3 ≤ b.card).card + L.card = 78 := by
  let P := (Finset.univ : Finset (Fin 13)).powersetCard 2
  have hPcard : P.card = 78 := by decide
  have hPeq : P = L.biUnion (fun b => b.powersetCard 2) := by
    ext p
    simp only [P, mem_powersetCard, subset_univ, true_and, mem_biUnion]
    constructor
    · intro hp2
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hp2
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      exact ⟨e, heL, by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption, card_pair hij⟩
    · rintro ⟨_, _, _, hp2⟩; exact hp2
  have hdisj : (L : Set Block13).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
    rw [mem_powersetCard] at hpa hpb
    have hsub : p ⊆ a ∩ b := subset_inter hpa.1 hpb.1
    have hle := (card_le_card hsub).trans (hlin a ha b hb hab)
    omega
  have hsum : ∑ b ∈ L, (b.powersetCard 2).card = 78 := by
    rw [← card_biUnion hdisj, ← hPeq, hPcard]
  have hterm : ∀ b ∈ L, (b.powersetCard 2).card =
      1 + (if 3 ≤ b.card then 2 else 0) + (if b.card = 4 then 3 else 0) := by
    intro b hbL
    rw [card_powersetCard]
    have h2 := hsize b hbL
    have h4 := hb4 b hbL
    interval_cases h : b.card <;> decide
  have hsum2 : ∑ b ∈ L, (b.powersetCard 2).card =
      L.card + 2 * (L.filter fun b => 3 ≤ b.card).card +
        3 * (L.filter fun b => b.card = 4).card := by
    rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib]
    simp only [sum_const, smul_eq_mul, mul_one, sum_ite, sum_const_zero, add_zero]
    ring
  omega

/-- Exact vertex-degree partition when all blocks in `L3` have size `4`:
`d_2(v) + 3 * d_4(v) = 12`. -/
private lemma deg2_add_three_deg4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (honly24 : ∀ b ∈ L, b.card = 2 ∨ b.card = 4)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hunion : Finset.univ.erase v = Bv.biUnion (fun b => b.erase v) := by
    ext u
    simp only [mem_erase, mem_univ, and_true, mem_biUnion, Bv, mem_filter]
    constructor
    · intro huv
      obtain ⟨e, heL, hve, hue⟩ := hcov v u huv.symm
      exact ⟨e, ⟨heL, hve⟩, huv, hue⟩
    · rintro ⟨_, _, huv, _⟩; exact huv
  have hdisj : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun u hua hub => ?_
    have hva : v ∈ a := (mem_filter.mp ha).2
    have hvb : v ∈ b := (mem_filter.mp hb).2
    have huv : u ≠ v := (mem_erase.mp hua).1
    have hsub : ({u, v} : Finset (Fin 13)) ⊆ a ∩ b := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_erase.mp hua).2, (mem_erase.mp hub).2⟩
      · exact mem_inter.mpr ⟨hva, hvb⟩
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
    rw [card_pair huv] at hle
    omega
  have h12 : (Finset.univ.erase v).card = 12 := by
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hsum : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    rw [← card_biUnion hdisj, ← hunion, h12]
  have hterm : ∀ b ∈ Bv, (b.erase v).card =
      (if b.card = 2 then 1 else 0) + (if b.card = 4 then 3 else 0) := by
    intro b hb
    obtain ⟨hbL, hvb⟩ := mem_filter.mp hb
    rw [card_erase_of_mem hvb]
    rcases honly24 b hbL with h | h <;> simp [h]
  have hsum2 : ∑ b ∈ Bv, (b.erase v).card =
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by
    rw [sum_congr rfl hterm, sum_add_distrib]
    simp only [sum_ite, sum_const, smul_eq_mul, mul_one, sum_const_zero, add_zero]
    have hf2 : Bv.filter (fun b => b.card = 2) = L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
      ext b; simp only [Bv, mem_filter]; tauto
    have hf4 : Bv.filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4 ∧ v ∈ b) := by
      ext b; simp only [Bv, mem_filter]; tauto
    rw [hf2, hf4]; ring
  omega

/-- Transferring an `L2`-level `hMcore` witness to any `M ⊆ L` containing `L3`. -/
private lemma contradict_hMcore_of_L2 {L : Finset Block13}
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNdisj : ∀ A e, e ∈ N (c3 A) → Disjoint A.1 e)
    (hdeg : ∀ v, k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13)
    (hacyc : ∀ B, B ⊆ Finset.univ.filter (fun v =>
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
      B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    False := by
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  apply hno
  refine ⟨k, c3, N, hc3, hNmatch, hNdisj, ?_, ?_⟩
  · intro v
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
      sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl
    have hle := card_le_card hsub
    have := hdeg v
    omega
  · intro B hB hBne
    have hBsub : B ⊆ Finset.univ.filter (fun v =>
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) := by
      intro v hvB
      have hvM := (mem_filter.mp (hB hvB)).2
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
        sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl
      have hle := card_le_card hsub
      have hdv := hdeg v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    obtain ⟨x, hxB, hdegx⟩ := hacyc B hBsub hBne
    refine ⟨x, hxB, ?_⟩
    have hsub : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B) ⊆
        (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B) :=
      filter_subset_filter _ (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
    exact (card_le_card hsub).trans hdegx

/-- Star acyclicity: if every edge of `E` has size `2`, no edge of `E` is contained in `S`,
and `T ⊆ S ∪ {w*}` (or `T ⊆ S`), then `E` is acyclic on `T`. -/
private lemma star_acyclic (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (S : Finset (Fin 13)) (hno_in_S : ∀ e ∈ E, ¬ e ⊆ S)
    (w : Fin 13) (T : Finset (Fin 13)) (hT : T ⊆ insert w S) :
    ∀ B, B ⊆ T → B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  by_cases hother : ∃ x ∈ B, x ≠ w
  · obtain ⟨x, hxB, hxw⟩ := hother
    have hxS : x ∈ S := by
      have hxT := hT (hBT hxB)
      rw [mem_insert] at hxT
      exact hxT.resolve_left hxw
    refine ⟨x, hxB, ?_⟩
    have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, w}} := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE2 e heE)
      have haB : a ∈ B := heB (by simp)
      have hbB : b ∈ B := heB (by simp)
      have hneS : ¬ ({a, b} : Block13) ⊆ S := hno_in_S _ heE
      have hxab : x = a ∨ x = b := by simpa using hxe
      rw [mem_singleton]
      rcases hxab with rfl | rfl
      · have hbw : b = w := by
          by_contra hne
          have hbS : b ∈ S := (mem_insert.mp (hT (hBT hbB))).resolve_left hne
          apply hneS; intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [hbw]
      · have haw : a = w := by
          by_contra hne
          have haS : a ∈ S := (mem_insert.mp (hT (hBT haB))).resolve_left hne
          apply hneS; intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [haw, Finset.pair_comm]
    exact (card_le_card hsub).trans (by simp)
  · push Not at hother
    obtain ⟨x, hxB⟩ := hBne
    have hxw : x = w := hother x hxB
    refine ⟨x, hxB, ?_⟩
    have hempty : (E.filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heE, _, heB⟩ := mem_filter.mp he
      have h2 := hE2 e heE
      have hB1 : B.card ≤ 1 := by
        have hsub : B ⊆ {w} := fun z hz => mem_singleton.mpr (hother z hz)
        exact (card_le_card hsub).trans (by simp)
      have := card_le_card heB
      omega
    rw [hempty, card_empty]; omega

/-- Graph degree relation on induced subgraph `V = {v // v ∉ S}` of `E ⊆ L2` on `Fin 13`:
`|V| + deg_E(u) ≤ G.degree u + 13`. -/
private lemma induced_deg_rel {S : Finset (Fin 13)} {E : Finset Block13}
    (hE2 : ∀ e ∈ E, e.card = 2)
    (G : SimpleGraph {v : Fin 13 // v ∉ S}) [DecidableRel G.Adj]
    (hGadj : ∀ u w : {v : Fin 13 // v ∉ S}, G.Adj u w ↔ ({u.1, w.1} : Block13) ∈ E)
    (u : {v : Fin 13 // v ∉ S}) :
    Fintype.card {v : Fin 13 // v ∉ S} + (E.filter fun e => u.1 ∈ e).card ≤
      G.degree u + 13 := by
  let V := {v : Fin 13 // v ∉ S}
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  let nonU : Finset V := (Finset.univ.erase u).filter (fun w => ¬ G.Adj u w)
  let nbrU : Finset V := G.neighborFinset u
  have hdisjU : Disjoint nbrU nonU := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rw [SimpleGraph.mem_neighborFinset] at h1
    exact (mem_filter.mp h2).2 h1
  have hunionU : nbrU ∪ nonU = Finset.univ.erase u := by
    ext w
    simp only [nbrU, nonU, mem_union, SimpleGraph.mem_neighborFinset, mem_filter, mem_erase,
      mem_univ, and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact (G.ne_of_adj h).symm
      · exact hne
    · intro hne; by_cases ha : G.Adj u w <;> tauto
  have hcardU : G.degree u + nonU.card = Fintype.card V - 1 := by
    have h1 := congrArg Finset.card hunionU
    rw [card_union_of_disjoint hdisjU, SimpleGraph.card_neighborFinset_eq_degree,
      card_erase_of_mem (mem_univ u), card_univ] at h1
    exact h1
  let nonV : Finset (Fin 13) :=
    (Finset.univ.erase u.1).filter (fun w => ({u.1, w} : Block13) ∉ E)
  let nbrV : Finset (Fin 13) :=
    (Finset.univ.erase u.1).filter (fun w => ({u.1, w} : Block13) ∈ E)
  have hnonU_le : nonU.card ≤ nonV.card := by
    refine card_le_card_of_injOn Subtype.val ?_ ?_
    · intro w hw
      obtain ⟨hwne, hna⟩ := mem_filter.mp hw
      have hne1 : w.1 ≠ u.1 := fun heq => (mem_erase.mp hwne).1 (Subtype.ext heq)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne1, mem_univ _⟩, fun hm => hna ((hGadj u w).mpr hm)⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
  have hcardV : nbrV.card + nonV.card = 12 := by
    have hd : Disjoint nbrV nonV := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hu : nbrV ∪ nonV = Finset.univ.erase u.1 := by
      ext w; simp only [nbrV, nonV, mem_union, mem_filter]; tauto
    have h1 := congrArg Finset.card hu
    rw [card_union_of_disjoint hd, card_erase_of_mem (mem_univ u.1), card_univ,
      Fintype.card_fin] at h1
    exact h1
  have hnbrV_eq : nbrV.card = (E.filter fun e => u.1 ∈ e).card := by
    refine card_bij (fun w _ => ({u.1, w} : Block13)) ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨(mem_filter.mp hw).2, by simp⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hne1 : w₁ ≠ u.1 := (mem_erase.mp (mem_filter.mp hw₁).1).1
      have hmem : w₁ ∈ ({u.1, w₂} : Block13) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exact (hne1 h).elim
      · exact h
    · intro e he
      obtain ⟨heE, hue⟩ := mem_filter.mp he
      obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (hE2 e heE)
      have hx : u.1 = x ∨ u.1 = y := by simpa [hexy] using hue
      rcases hx with rfl | rfl
      · exact ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hxy.symm, mem_univ _⟩, hexy ▸ heE⟩, hexy.symm⟩
      · exact ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxy, mem_univ _⟩,
          by rw [Finset.pair_comm]; exact hexy ▸ heE⟩, by rw [Finset.pair_comm]; exact hexy.symm⟩
  dsimp only [V] at hcardU
  have hposV : 0 < Fintype.card {v : Fin 13 // v ∉ S} := Fintype.card_pos_iff.mpr ⟨u⟩
  omega

/-- Extract a matching `Nk ⊆ E` from a `SimpleGraph.Subgraph` matching `M` on `V = {v // v ∉ S}`. -/
private lemma extract_matching_from_subgraph {S : Finset (Fin 13)} {E : Finset Block13}
    (hE2 : ∀ e ∈ E, e.card = 2)
    (G : SimpleGraph {v : Fin 13 // v ∉ S})
    (hGadj : ∀ u w : {v : Fin 13 // v ∉ S}, G.Adj u w ↔ ({u.1, w.1} : Block13) ∈ E)
    (M : G.Subgraph) (hM : M.IsMatching) :
    let Nk := E.filter fun e => ∃ u w : {v : Fin 13 // v ∉ S}, M.Adj u w ∧ e = {u.1, w.1}
    Nk ⊆ E ∧
    (∀ e ∈ Nk, Disjoint e S) ∧
    (∀ e₁ ∈ Nk, ∀ e₂ ∈ Nk, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ u : {v : Fin 13 // v ∉ S},
      ((E \ Nk).filter fun e => u.1 ∈ e).card =
        if u ∈ M.verts then (E.filter fun e => u.1 ∈ e).card - 1
        else (E.filter fun e => u.1 ∈ e).card) ∧
    (∀ v ∈ S, ((E \ Nk).filter fun e => v ∈ e).card = (E.filter fun e => v ∈ e).card) := by
  intro Nk
  have hsub : Nk ⊆ E := filter_subset _ _
  have hdisjS : ∀ e ∈ Nk, Disjoint e S := by
    intro e he
    obtain ⟨_, u, w, _, rfl⟩ := mem_filter.mp he
    rw [Finset.disjoint_left]
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact u.2
    · exact w.2
  have hmatch : ∀ e₁ ∈ Nk, ∀ e₂ ∈ Nk, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, u₁, w₁, hadj₁, rfl⟩ := mem_filter.mp he₁
    obtain ⟨_, u₂, w₂, hadj₂, rfl⟩ := mem_filter.mp he₂
    simp only [mem_insert, mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · have hu : u₁ = u₂ := Subtype.ext h; subst hu
      have hw := hM.eq_of_adj_left hadj₁ hadj₂
      exact hne (by rw [hw])
    · have hu : u₁ = w₂ := Subtype.ext h; subst hu
      have hw := hM.eq_of_adj_left hadj₁ (M.adj_symm hadj₂)
      exact hne (by rw [hw, Finset.pair_comm])
    · have hu : w₁ = u₂ := Subtype.ext h; subst hu
      have hw := hM.eq_of_adj_left (M.adj_symm hadj₁) hadj₂
      exact hne (by rw [hw, Finset.pair_comm])
    · have hu : w₁ = w₂ := Subtype.ext h; subst hu
      have hw := hM.eq_of_adj_left (M.adj_symm hadj₁) (M.adj_symm hadj₂)
      exact hne (by rw [hw])
  have hdeg_eq : ∀ v : Fin 13,
      ((E \ Nk).filter fun e => v ∈ e).card + (Nk.filter fun e => v ∈ e).card =
        (E.filter fun e => v ∈ e).card := by
    intro v
    have hd : Disjoint ((E \ Nk).filter fun e => v ∈ e) (Nk.filter fun e => v ∈ e) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
    have hu : ((E \ Nk).filter fun e => v ∈ e) ∪ (Nk.filter fun e => v ∈ e) =
        E.filter fun e => v ∈ e := by
      ext e; simp only [mem_union, mem_filter, mem_sdiff]
      constructor
      · rintro (⟨⟨heE, _⟩, hv⟩ | ⟨heN, hv⟩)
        · exact ⟨heE, hv⟩
        · exact ⟨hsub heN, hv⟩
      · rintro ⟨heE, hv⟩; by_cases heN : e ∈ Nk <;> tauto
    rw [← card_union_of_disjoint hd, hu]
  refine ⟨hsub, hdisjS, hmatch, ?_, ?_⟩
  · intro u
    have hsplit := hdeg_eq u.1
    by_cases huM : u ∈ M.verts
    · rw [if_pos huM]
      obtain ⟨w, hadj, _⟩ := hM huM
      have he_mem : ({u.1, w.1} : Block13) ∈ Nk.filter (fun e => u.1 ∈ e) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨(hGadj u w).mp (M.adj_sub hadj), u, w, hadj, rfl⟩,
          by simp⟩
      have hcard1 : (Nk.filter fun e => u.1 ∈ e).card = 1 := by
        refine card_eq_one.mpr ⟨{u.1, w.1}, ?_⟩
        ext e; simp only [mem_singleton]
        constructor
        · intro he
          by_contra hne
          have hd := hmatch e (mem_filter.mp he).1 {u.1, w.1} (mem_filter.mp he_mem).1 hne
          exact Finset.disjoint_left.mp hd (mem_filter.mp he).2 (by simp)
        · rintro rfl; exact he_mem
      omega
    · rw [if_neg huM]
      have hcard0 : (Nk.filter fun e => u.1 ∈ e).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heN, hue⟩ := mem_filter.mp he
        obtain ⟨_, a, b, hadj, rfl⟩ := mem_filter.mp heN
        simp only [mem_insert, mem_singleton] at hue
        rcases hue with h | h
        · exact huM ((Subtype.ext h) ▸ M.edge_vert hadj)
        · exact huM ((Subtype.ext h) ▸ M.edge_vert (M.adj_symm hadj))
      omega
  · intro v hvS
    have hsplit := hdeg_eq v
    have hcard0 : (Nk.filter fun e => v ∈ e).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      exact Finset.disjoint_left.mp (hdisjS e (mem_filter.mp he).1) (mem_filter.mp he).2 hvS
    omega

/- ## General degree, pair-counting, pigeonhole, schedule, and extremal engines -/

lemma deg_eq_12_gen (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) (v : Fin 13) :
    (L.filter fun b => b.card = 2 ∧ v ∈ b).card +
      3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hdisj : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have hxv : x ≠ v := (mem_erase.mp hxa).1
    have hxa' : x ∈ a := (mem_erase.mp hxa).2
    have hxb' : x ∈ b := (mem_erase.mp hxb).2
    have hva : v ∈ a := (mem_filter.mp ha).2
    have hvb : v ∈ b := (mem_filter.mp hb).2
    have hsub : ({x, v} : Block13) ⊆ a ∩ b := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hxa', hxb'⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hva, hvb⟩
    have h2 : 2 ≤ (a ∩ b).card := by
      calc 2 = ({x, v} : Block13).card := (card_pair hxv).symm
        _ ≤ (a ∩ b).card := card_le_card hsub
    have h1 := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  have hunion : Bv.biUnion (fun b => b.erase v) = Finset.univ.erase v := by
    ext x
    simp only [mem_biUnion, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨b, _, hxv, _⟩; exact hxv
    · intro hxv
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hxv.symm
      exact ⟨e, mem_filter.mpr ⟨heL, hve⟩, hxv, hxe⟩
  have hsum : ∑ b ∈ Bv, (b.card - 1) = 12 := by
    have hc1 := card_biUnion hdisj
    rw [hunion, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc1
    have hcongr : ∑ b ∈ Bv, (b.erase v).card = ∑ b ∈ Bv, (b.card - 1) := by
      refine sum_congr rfl fun b hb => ?_
      exact card_erase_of_mem (mem_filter.mp hb).2
    omega
  have hpart : ∀ b ∈ Bv, b.card = 2 ∨ b.card = 3 ∨ b.card = 4 := by
    intro b hb
    have hL := (mem_filter.mp hb).1
    have h2 := hsize b hL
    have h4 := hb4 b hL
    omega
  have hsplit : ∑ b ∈ Bv, (b.card - 1) =
      (Bv.filter fun b => b.card = 2).card +
      2 * (Bv.filter fun b => b.card = 3).card +
      3 * (Bv.filter fun b => b.card = 4).card := by
    have h1 : ∀ b ∈ Bv, b.card - 1 =
        (if b.card = 2 then 1 else 0) + (if b.card = 3 then 2 else 0) + (if b.card = 4 then 3 else 0) := by
      intro b hb
      rcases hpart b hb with h | h | h <;> simp [h]
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, smul_eq_mul, mul_zero, add_zero, mul_one]
    ring
  have hf2 : Bv.filter (fun b => b.card = 2) = L.filter (fun b => b.card = 2 ∧ v ∈ b) := by
    ext b; simp only [Bv, mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have hf3 : Bv.filter (fun b => b.card = 3) = L.filter (fun b => b.card = 3 ∧ v ∈ b) := by
    ext b; simp only [Bv, mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have hf4 : Bv.filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4 ∧ v ∈ b) := by
    ext b; simp only [Bv, mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  rw [hf2, hf3, hf4] at hsplit
  omega

lemma sum_d4_eq (L : Finset Block13) :
    ∑ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card =
      4 * (L.filter fun b => b.card = 4).card := by
  let L4 := L.filter fun b => b.card = 4
  have h1 : ∀ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card =
      ∑ b ∈ L4, if v ∈ b then 1 else 0 := by
    intro v
    rw [sum_boole, Nat.cast_id]
    congr 1; ext b; simp only [L4, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ b ∈ L4, (∑ v : Fin 13, if v ∈ b then 1 else 0) = 4 := by
    intro b hb
    rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
    exact (mem_filter.mp hb).2
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

lemma sum_offDiag_d4 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    let L4 := L.filter fun b => b.card = 4
    ∑ v : Fin 13, (L4.filter fun b => v ∈ b).card * ((L4.filter fun b => v ∈ b).card - 1) =
      (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by
  intro L4
  have hlhs : ∀ v : Fin 13,
      (L4.filter fun b => v ∈ b).card * ((L4.filter fun b => v ∈ b).card - 1) =
      (L4.offDiag.filter fun p => v ∈ p.1 ∧ v ∈ p.2).card := by
    intro v
    have h := offDiag_card (s := L4.filter fun b => v ∈ b)
    have heq : (L4.filter fun b => v ∈ b).offDiag =
        L4.offDiag.filter fun p => v ∈ p.1 ∧ v ∈ p.2 := by
      ext ⟨a, b⟩
      simp only [mem_offDiag, mem_filter]
      exact ⟨fun ⟨⟨ha, hva⟩, ⟨hb, hvb⟩, hne⟩ => ⟨⟨ha, hb, hne⟩, hva, hvb⟩,
             fun ⟨⟨ha, hb, hne⟩, hva, hvb⟩ => ⟨⟨ha, hva⟩, ⟨hb, hvb⟩, hne⟩⟩
    rw [← heq]
    have hmul : ∀ n : ℕ, n * (n - 1) = n * n - n := by
      intro n; cases n with | zero => simp | succ m => simp [Nat.mul_add_one]
    rw [hmul, ← h]
  simp_rw [hlhs]
  have hdisj : ((Finset.univ : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint
      (fun v => L4.offDiag.filter fun p => v ∈ p.1 ∧ v ∈ p.2) := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    obtain ⟨hp, hv1a, hv1b⟩ := mem_filter.mp h1
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
    obtain ⟨_, hv2a, hv2b⟩ := mem_filter.mp h2
    have hsub : ({v₁, v₂} : Block13) ⊆ a ∩ b := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hv1a, hv1b⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hv2a, hv2b⟩
    have h2c : 2 ≤ (a ∩ b).card := by
      calc 2 = ({v₁, v₂} : Block13).card := (card_pair hne).symm
        _ ≤ (a ∩ b).card := card_le_card hsub
    have h1c := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  rw [← card_biUnion hdisj]
  congr 1; ext ⟨a, b⟩
  simp only [mem_biUnion, mem_univ, true_and, mem_filter, Finset.Nonempty, mem_inter]
  exact ⟨fun ⟨v, hp, hva, hvb⟩ => ⟨hp, v, hva, hvb⟩,
         fun ⟨hp, v, hva, hvb⟩ => ⟨v, hp, hva, hvb⟩⟩

lemma k4_le_two_of_n4_le_8 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 8) :
    (Finset.univ.filter fun v : Fin 13 =>
      (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card ≤ 2 := by
  let L4 := L.filter fun b => b.card = 4
  let K4 := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4
  change K4.card ≤ 2
  by_contra hgt
  have h3 : 3 ≤ K4.card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hScard
  have hL4_eq : ∀ u : Fin 13, (L4.filter fun b => u ∈ b) = L.filter fun b => b.card = 4 ∧ u ∈ b := by
    intro u; ext b; simp only [L4, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hx4 : (L4.filter fun b => x ∈ b).card = 4 := by
    rw [hL4_eq]; exact (mem_filter.mp (hSsub (by simp))).2
  have hy4 : (L4.filter fun b => y ∈ b).card = 4 := by
    rw [hL4_eq]; exact (mem_filter.mp (hSsub (by simp))).2
  have hz4 : (L4.filter fun b => z ∈ b).card = 4 := by
    rw [hL4_eq]; exact (mem_filter.mp (hSsub (by simp))).2
  have hinter_le1 : ∀ u v : Fin 13, u ≠ v →
      ((L4.filter fun b => u ∈ b) ∩ (L4.filter fun b => v ∈ b)).card ≤ 1 := by
    intro u v huv
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
    obtain ⟨hb1, hb2⟩ := mem_inter.mp hb
    have hsub : ({u, v} : Block13) ⊆ a ∩ b := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_inter.mpr ⟨(mem_filter.mp ha1).2, (mem_filter.mp hb1).2⟩
      · rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(mem_filter.mp ha2).2, (mem_filter.mp hb2).2⟩
    have h2c : 2 ≤ (a ∩ b).card := by
      calc 2 = ({u, v} : Block13).card := (card_pair huv).symm
        _ ≤ (a ∩ b).card := card_le_card hsub
    have h1c := hlin a (mem_filter.mp (mem_filter.mp ha1).1).1 b (mem_filter.mp (mem_filter.mp hb1).1).1 hab
    omega
  set Sx := L4.filter fun b => x ∈ b
  set Sy := L4.filter fun b => y ∈ b
  set Sz := L4.filter fun b => z ∈ b
  have hx4' : Sx.card = 4 := hx4
  have hy4' : Sy.card = 4 := hy4
  have hz4' : Sz.card = 4 := hz4
  have hxy1 : (Sx ∩ Sy).card ≤ 1 := hinter_le1 x y hxy
  have hxz1 : (Sx ∩ Sz).card ≤ 1 := hinter_le1 x z hxz
  have hyz1 : (Sy ∩ Sz).card ≤ 1 := hinter_le1 y z hyz
  have hu1 : (Sx ∪ Sy).card + (Sx ∩ Sy).card = Sx.card + Sy.card := card_union_add_card_inter Sx Sy
  have hu2 : ((Sx ∪ Sy) ∪ Sz).card + ((Sx ∪ Sy) ∩ Sz).card = (Sx ∪ Sy).card + Sz.card :=
    card_union_add_card_inter (Sx ∪ Sy) Sz
  have hdist : (Sx ∪ Sy) ∩ Sz = (Sx ∩ Sz) ∪ (Sy ∩ Sz) := union_inter_distrib_right Sx Sy Sz
  have hle2 : ((Sx ∪ Sy) ∩ Sz).card ≤ (Sx ∩ Sz).card + (Sy ∩ Sz).card := by
    rw [hdist]; exact card_union_le _ _
  have hsubL4 : (Sx ∪ Sy) ∪ Sz ⊆ L4 := by
    intro b hb
    rcases mem_union.mp hb with hb1 | hb2
    · rcases mem_union.mp hb1 with h | h <;> exact (mem_filter.mp h).1
    · exact (mem_filter.mp hb2).1
  have hcardL4 : ((Sx ∪ Sy) ∪ Sz).card ≤ L4.card := card_le_card hsubL4
  have hn4' : L4.card ≤ 8 := hn4
  omega

lemma magic_L4_identities (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) :
    let L4 := L.filter fun b => b.card = 4
    let d4 := fun v : Fin 13 => (L4.filter fun b => v ∈ b).card
    let w0 := (Finset.univ.filter fun v => d4 v = 0).card
    let w1 := (Finset.univ.filter fun v => d4 v = 1).card
    let w2 := (Finset.univ.filter fun v => d4 v = 2).card
    let k3 := (Finset.univ.filter fun v => d4 v = 3).card
    let k4 := (Finset.univ.filter fun v => d4 v = 4).card
    let c2x2 := (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card
    w0 + w1 + w2 + k3 + k4 = 13 ∧
    w1 + 2 * w2 + 3 * k3 + 4 * k4 = 4 * L4.card ∧
    2 * w2 + 6 * k3 + 12 * k4 = c2x2 ∧
    c2x2 ≤ L4.card * (L4.card - 1) := by
  intro L4 d4 w0 w1 w2 k3 k4 c2x2
  have hd4_le4 : ∀ v : Fin 13, d4 v ≤ 4 := by
    intro v
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    have heq : d4 v = (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by
      dsimp only [d4]; congr 1; ext b; simp only [L4, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    omega
  have hsum1 : w0 + w1 + w2 + k3 + k4 = 13 := by
    have hpart : ∀ v : Fin 13, (1 : ℕ) =
        (if d4 v = 0 then 1 else 0) + (if d4 v = 1 then 1 else 0) +
        (if d4 v = 2 then 1 else 0) + (if d4 v = 3 then 1 else 0) +
        (if d4 v = 4 then 1 else 0) := by
      intro v; have := hd4_le4 v; interval_cases (d4 v) <;> rfl
    have h13 : (∑ _v : Fin 13, (1 : ℕ)) = 13 := by simp
    rw [← h13, sum_congr rfl (fun v _ => hpart v)]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
    rfl
  have hsum2 : w1 + 2 * w2 + 3 * k3 + 4 * k4 = 4 * L4.card := by
    have hpart : ∀ v : Fin 13, d4 v =
        (if d4 v = 1 then 1 else 0) + (if d4 v = 2 then 2 else 0) +
        (if d4 v = 3 then 3 else 0) + (if d4 v = 4 then 4 else 0) := by
      intro v; have := hd4_le4 v; interval_cases (d4 v) <;> rfl
    have hsd := sum_d4_eq L
    have hcongr : ∑ v : Fin 13, d4 v = ∑ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by
      refine sum_congr rfl fun v _ => ?_
      dsimp only [d4]; congr 1; ext b; simp only [L4, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    have hlhs : ∑ v : Fin 13, d4 v = w1 + 2 * w2 + 3 * k3 + 4 * k4 := by
      rw [sum_congr rfl (fun v _ => hpart v)]
      simp only [sum_add_distrib, sum_ite, sum_const, smul_eq_mul, mul_zero, add_zero, mul_one]
      change w1 + w2 * 2 + k3 * 3 + k4 * 4 = _; ring
    have hsd' : ∑ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4 * L4.card := hsd
    omega
  have hsum3 : 2 * w2 + 6 * k3 + 12 * k4 = c2x2 := by
    have hpart : ∀ v : Fin 13, d4 v * (d4 v - 1) =
        (if d4 v = 2 then 2 else 0) + (if d4 v = 3 then 6 else 0) +
        (if d4 v = 4 then 12 else 0) := by
      intro v; have := hd4_le4 v; interval_cases (d4 v) <;> rfl
    have hoff := sum_offDiag_d4 L hlin
    dsimp only at hoff
    have hlhs : ∑ v : Fin 13, d4 v * (d4 v - 1) = 2 * w2 + 6 * k3 + 12 * k4 := by
      rw [sum_congr rfl (fun v _ => hpart v)]
      simp only [sum_add_distrib, sum_ite, sum_const, smul_eq_mul, mul_zero, add_zero]
      change w2 * 2 + k3 * 6 + k4 * 12 = _; ring
    exact hlhs.symm.trans hoff
  have hle : c2x2 ≤ L4.card * (L4.card - 1) := by
    calc c2x2 ≤ L4.offDiag.card := card_le_card (filter_subset _ _)
      _ = L4.card * L4.card - L4.card := offDiag_card (s := L4)
      _ = L4.card * (L4.card - 1) := by
        cases h : L4.card with | zero => simp | succ m => simp [Nat.mul_add_one]
  exact ⟨hsum1, hsum2, hsum3, hle⟩

lemma two_3blocks_common_4blocks_le_6 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {b₁ b₂ : Block13} (hb₁ : b₁ ∈ L) (hb₁3 : b₁.card = 3)
    (hb₂ : b₂ ∈ L) (hb₂3 : b₂.card = 3) (hne : b₁ ≠ b₂)
    (hinter : (b₁ ∩ b₂).Nonempty) :
    ((L.filter fun a => a.card = 4).filter fun a =>
      (a ∩ b₁).Nonempty ∧ (a ∩ b₂).Nonempty).card ≤ 6 := by
  obtain ⟨x, hx⟩ := hinter
  obtain ⟨hxb₁, hxb₂⟩ := mem_inter.mp hx
  let L4 := L.filter fun a => a.card = 4
  let C := L4.filter fun a => (a ∩ b₁).Nonempty ∧ (a ∩ b₂).Nonempty
  let C1 := C.filter fun a => x ∈ a
  let C2 := C.filter fun a => x ∉ a
  have hsplit : C.card = C1.card + C2.card := (card_filter_add_card_filter_not (s := C) (fun a => x ∈ a)).symm
  have hd3x : 2 ≤ (L.filter fun b => b.card = 3 ∧ x ∈ b).card := by
    have hsub : ({b₁, b₂} : Finset Block13) ⊆ L.filter fun b => b.card = 3 ∧ x ∈ b := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact mem_filter.mpr ⟨hb₁, hb₁3, hxb₁⟩
      · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨hb₂, hb₂3, hxb₂⟩
    calc 2 = ({b₁, b₂} : Finset Block13).card := (card_pair hne).symm
      _ ≤ _ := card_le_card hsub
  have hd4x : (L.filter fun b => b.card = 4 ∧ x ∈ b).card ≤ 2 := by
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 x
    omega
  have hC1 : C1.card ≤ 2 := by
    have hsub : C1 ⊆ L.filter fun b => b.card = 4 ∧ x ∈ b := by
      intro a ha
      obtain ⟨haC, hxa⟩ := mem_filter.mp ha
      obtain ⟨ha4, _⟩ := mem_filter.mp haC
      obtain ⟨haL, hac4⟩ := mem_filter.mp ha4
      exact mem_filter.mpr ⟨haL, hac4, hxa⟩
    exact (card_le_card hsub).trans hd4x
  have hC2 : C2.card ≤ 4 := by
    let P := (b₁.erase x) ×ˢ (b₂.erase x)
    have hPcard : P.card = 4 := by
      rw [card_product, card_erase_of_mem hxb₁, card_erase_of_mem hxb₂, hb₁3, hb₂3]
    have hex : ∀ a ∈ C2, ∃ p ∈ P, p.1 ∈ a ∧ p.2 ∈ a := by
      intro a ha
      obtain ⟨haC, hxna⟩ := mem_filter.mp ha
      obtain ⟨_, ⟨y, hy⟩, ⟨z, hz⟩⟩ := mem_filter.mp haC
      obtain ⟨hya, hyb1⟩ := mem_inter.mp hy
      obtain ⟨hza, hzb2⟩ := mem_inter.mp hz
      have hyx : y ≠ x := fun h => hxna (h ▸ hya)
      have hzx : z ≠ x := fun h => hxna (h ▸ hza)
      exact ⟨(y, z), mem_product.mpr ⟨mem_erase.mpr ⟨hyx, hyb1⟩, mem_erase.mpr ⟨hzx, hzb2⟩⟩, hya, hza⟩
    choose f hfP hf1 hf2 using hex
    have hinj : Set.InjOn (fun a => if h : a ∈ C2 then f a h else (x, x)) (C2 : Set Block13) := by
      intro a₁ ha₁ a₂ ha₂ heq
      simp only [mem_coe] at ha₁ ha₂
      simp only [dif_pos ha₁, dif_pos ha₂] at heq
      by_contra hne12
      let y := (f a₁ ha₁).1
      let z := (f a₁ ha₁).2
      have hy1 : y ∈ a₁ := hf1 a₁ ha₁
      have hz1 : z ∈ a₁ := hf2 a₁ ha₁
      have hy2 : y ∈ a₂ := by change (f a₁ ha₁).1 ∈ a₂; rw [heq]; exact hf1 a₂ ha₂
      have hz2 : z ∈ a₂ := by change (f a₁ ha₁).2 ∈ a₂; rw [heq]; exact hf2 a₂ ha₂
      have hyz : y ≠ z := by
        intro hyz_eq
        have hyb1 : y ∈ b₁ := (mem_erase.mp (mem_product.mp (hfP a₁ ha₁)).1).2
        have hzb2 : z ∈ b₂ := (mem_erase.mp (mem_product.mp (hfP a₁ ha₁)).2).2
        have hyx : y ≠ x := (mem_erase.mp (mem_product.mp (hfP a₁ ha₁)).1).1
        have hsub : ({x, y} : Block13) ⊆ b₁ ∩ b₂ := by
          intro w hw
          rcases mem_insert.mp hw with rfl | hw
          · exact mem_inter.mpr ⟨hxb₁, hxb₂⟩
          · rw [mem_singleton.mp hw]; exact mem_inter.mpr ⟨hyb1, hyz_eq ▸ hzb2⟩
        have h2c : 2 ≤ (b₁ ∩ b₂).card := by
          calc 2 = ({x, y} : Block13).card := (card_pair hyx.symm).symm
            _ ≤ (b₁ ∩ b₂).card := card_le_card hsub
        have h1c := hlin b₁ hb₁ b₂ hb₂ hne
        omega
      have hsub : ({y, z} : Block13) ⊆ a₁ ∩ a₂ := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_inter.mpr ⟨hy1, hy2⟩
        · rw [mem_singleton.mp hw]; exact mem_inter.mpr ⟨hz1, hz2⟩
      have h2c : 2 ≤ (a₁ ∩ a₂).card := by
        calc 2 = ({y, z} : Block13).card := (card_pair hyz).symm
          _ ≤ (a₁ ∩ a₂).card := card_le_card hsub
      have ha₁L : a₁ ∈ L := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha₁).1).1).1
      have ha₂L : a₂ ∈ L := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha₂).1).1).1
      have h1c := hlin a₁ ha₁L a₂ ha₂L hne12
      omega
    have hle := Finset.card_le_card_of_injOn _ (fun a ha => by
      change (if h : a ∈ C2 then f a h else (x, x)) ∈ P
      rw [dif_pos (mem_coe.mp ha)]; exact hfP a (mem_coe.mp ha)) hinj
    omega
  change C.card ≤ 6
  omega

lemma avail_L2_ge_sub_card (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (B : Block13) (hvB : v ∉ B) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - B.card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  let Ebad := Ev.filter fun e => ¬ Disjoint e B
  have hsplit : (Ev.filter fun e => Disjoint e B).card + Ebad.card = Ev.card :=
    card_filter_add_card_filter_not (s := Ev) (fun e => Disjoint e B)
  have hbad_le : Ebad.card ≤ B.card := by
    have hex : ∀ e ∈ Ebad, ∃ u ∈ B, u ∈ e ∧ u ≠ v := by
      intro e he
      obtain ⟨_, hnd⟩ := mem_filter.mp he
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨u, hue, huB⟩ := hnd
      exact ⟨u, huB, hue, fun h => hvB (h ▸ huB)⟩
    choose f hfB hfe hfne using hex
    have hinj : Set.InjOn (fun e => if h : e ∈ Ebad then f e h else v) (Ebad : Set Block13) := by
      intro e₁ he₁ e₂ he₂ heq
      simp only [mem_coe] at he₁ he₂
      simp only [dif_pos he₁, dif_pos he₂] at heq
      by_contra hne
      let u := f e₁ he₁
      have hu1 : u ∈ e₁ := hfe e₁ he₁
      have hu2 : u ∈ e₂ := by change f e₁ he₁ ∈ e₂; rw [heq]; exact hfe e₂ he₂
      have hv1 : v ∈ e₁ := (mem_filter.mp (mem_filter.mp he₁).1).2.2
      have hv2 : v ∈ e₂ := (mem_filter.mp (mem_filter.mp he₂).1).2.2
      have hsub : ({u, v} : Block13) ⊆ e₁ ∩ e₂ := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_inter.mpr ⟨hu1, hu2⟩
        · rw [mem_singleton.mp hw]; exact mem_inter.mpr ⟨hv1, hv2⟩
      have h2c : 2 ≤ (e₁ ∩ e₂).card := by
        calc 2 = ({u, v} : Block13).card := (card_pair (hfne e₁ he₁)).symm
          _ ≤ (e₁ ∩ e₂).card := card_le_card hsub
      have h1c := hlin e₁ (mem_filter.mp (mem_filter.mp he₁).1).1 e₂ (mem_filter.mp (mem_filter.mp he₂).1).1 hne
      omega
    exact Finset.card_le_card_of_injOn _ (fun e he => by
      change (if h : e ∈ Ebad then f e h else v) ∈ B
      rw [dif_pos (mem_coe.mp he)]; exact hfB e (mem_coe.mp he)) hinj
  change Ev.card - B.card ≤ (Ev.filter fun e => Disjoint e B).card
  omega

lemma avail_L2_ge_sub_pred_of_inter (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (bv B : Block13) (hbv : bv ∈ L) (hbv3 : 3 ≤ bv.card) (hvbv : v ∈ bv)
    (hvB : v ∉ B) (hinter : (bv ∩ B).Nonempty) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (B.card - 1) ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card := by
  obtain ⟨z, hz⟩ := hinter
  obtain ⟨hzbv, hzB⟩ := mem_inter.mp hz
  have hzv : z ≠ v := fun h => hvB (h ▸ hzB)
  have hdisj_eq : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B) =
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (B.erase z)) := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨he, hd⟩; exact ⟨he, hd.mono_right (erase_subset z B)⟩
    · rintro ⟨⟨heL, he2, hve⟩, hd⟩
      refine ⟨⟨heL, he2, hve⟩, Finset.disjoint_left.mpr fun u hue huB => ?_⟩
      by_cases huz : u = z
      · subst huz
        have hne : e ≠ bv := fun h => by rw [h] at he2; omega
        have hsub : ({u, v} : Block13) ⊆ e ∩ bv := by
          intro w hw
          rcases mem_insert.mp hw with rfl | hw
          · exact mem_inter.mpr ⟨hue, hzbv⟩
          · rw [mem_singleton.mp hw]; exact mem_inter.mpr ⟨hve, hvbv⟩
        have h2c : 2 ≤ (e ∩ bv).card := by
          calc 2 = ({u, v} : Block13).card := (card_pair hzv).symm
            _ ≤ (e ∩ bv).card := card_le_card hsub
        have h1c := hlin e heL bv hbv hne
        omega
      · exact Finset.disjoint_left.mp hd hue (mem_erase.mpr ⟨huz, huB⟩)
  rw [hdisj_eq]
  have hvBe : v ∉ B.erase z := fun h => hvB (mem_erase.mp h).2
  have hcard : (B.erase z).card = B.card - 1 := card_erase_of_mem hzB
  rw [← hcard]
  exact avail_L2_ge_sub_card L hlin v (B.erase z) hvBe

lemma w1_distinct_4blocks_of_c2_56 (L : Finset Block13)
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    (hall : ∀ a ∈ L.filter fun b => b.card = 4, ∀ b ∈ L.filter fun b => b.card = 4,
      a ≠ b → (a ∩ b).Nonempty)
    (hk4 : ∀ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 3)
    {x y : Fin 13} (hxy : x ≠ y)
    (hx1 : (L.filter fun b => b.card = 4 ∧ x ∈ b).card = 1)
    (hy1 : (L.filter fun b => b.card = 4 ∧ y ∈ b).card = 1)
    {b : Block13} (hb : b ∈ L.filter fun a => a.card = 4) (hxb : x ∈ b) :
    y ∉ b := by
  intro hyb
  let L4 := L.filter fun a => a.card = 4
  have hother : (L4.erase b).card = 7 := by rw [card_erase_of_mem hb, hn4]
  have hsub : L4.erase b ⊆ ((b.erase x).erase y).biUnion (fun v => (L4.filter fun a => v ∈ a).erase b) := by
    intro a ha
    obtain ⟨hne, ha4⟩ := mem_erase.mp ha
    obtain ⟨v, hv⟩ := hall a ha4 b hb hne
    obtain ⟨hva, hvb⟩ := mem_inter.mp hv
    have hvx : v ≠ x := by
      intro rfl
      have h1 : (L4.filter fun c => v ∈ c).card = 1 := by
        convert hx1 using 2; ext c; simp only [L4, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
      have hsub2 : ({a, b} : Finset Block13) ⊆ L4.filter fun c => v ∈ c := by
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact mem_filter.mpr ⟨ha4, hva⟩
        · rw [mem_singleton.mp hc]; exact mem_filter.mpr ⟨hb, hxb⟩
      have h2 := card_le_card hsub2
      rw [card_pair hne] at h2; omega
    have hvy : v ≠ y := by
      intro rfl
      have h1 : (L4.filter fun c => v ∈ c).card = 1 := by
        convert hy1 using 2; ext c; simp only [L4, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
      have hsub2 : ({a, b} : Finset Block13) ⊆ L4.filter fun c => v ∈ c := by
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact mem_filter.mpr ⟨ha4, hva⟩
        · rw [mem_singleton.mp hc]; exact mem_filter.mpr ⟨hb, hyb⟩
      have h2 := card_le_card hsub2
      rw [card_pair hne] at h2; omega
    exact mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, hvb⟩⟩,
      mem_erase.mpr ⟨hne, mem_filter.mpr ⟨ha4, hva⟩⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  have hterm : ∀ v ∈ (b.erase x).erase y, ((L4.filter fun a => v ∈ a).erase b).card ≤ 2 := by
    intro v hv
    have hvb : v ∈ b := (mem_erase.mp (mem_erase.mp hv).2).2
    have h3 : (L4.filter fun a => v ∈ a).card ≤ 3 := by
      have := hk4 v
      convert this using 1; congr 1; ext c; simp only [L4, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    have hbmem : b ∈ L4.filter fun a => v ∈ a := mem_filter.mpr ⟨hb, hvb⟩
    rw [card_erase_of_mem hbmem]; omega
  have hsum_le : ∑ v ∈ (b.erase x).erase y, ((L4.filter fun a => v ∈ a).erase b).card ≤
      ∑ _v ∈ (b.erase x).erase y, 2 := sum_le_sum hterm
  have hcard_er : ((b.erase x).erase y).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyb⟩), card_erase_of_mem hxb, (mem_filter.mp hb).2]
  simp only [sum_const, smul_eq_mul, hcard_er] at hsum_le
  omega

lemma exists_antitone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → f (e j) ≤ f (e i)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmax, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let f' : Fin k → ℕ := fun i => f (cmax.succAbove i)
    obtain ⟨e', he'⟩ := exists_antitone_perm k f'
    let toFun : Fin (k + 1) → Fin (k + 1) :=
      Fin.cases cmax (fun i => cmax.succAbove (e' i))
    have hinj : Function.Injective toFun := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab.symm (Fin.succAbove_ne cmax (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab (Fin.succAbove_ne cmax (e' i))
        | succ j =>
          simp only [toFun, Fin.cases_succ] at hab
          exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    let e : Fin (k + 1) ≃ Fin (k + 1) :=
      Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)
    refine ⟨e, fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [e, Equiv.ofBijective_apply, toFun, Fin.cases_zero]
      exact hmax (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp [Fin.le_def])
      | succ j' =>
        simp only [e, Equiv.ofBijective_apply, toFun, Fin.cases_succ]
        exact he' i' j' (Fin.succ_le_succ_iff.mp hij)

set_option maxHeartbeats 800000 in
lemma build_precover_dynamic (L : Finset Block13)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (ord : Fin k ≃ Fin k)
    (need : Fin 13 → ℕ)
    (A : Fin k → Finset (Fin 13))
    (hforb : ∀ t : Fin k, ∀ v ∈ A t, ∀ b : ↑(L.filter fun b => 3 ≤ b.card),
      c3 b = ord t → v ∉ b.1)
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin k => v ∈ A t).card)
    (hcap : ∀ t : Fin k, ∀ v ∈ A t,
      (A t).card + min
        (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧
          ∀ b : ↑(L.filter fun b => 3 ≤ b.card), c3 b = ord t' → v ∉ b.1).card
        (need v - 1) ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e =>
        ∀ b : ↑(L.filter fun b => 3 ≤ b.card), c3 b = ord t → Disjoint e b.1).card) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ b : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ k),
      ∃ M : Fin s → Finset Block13,
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ b : ↑L3, c3 b = ord ⟨i.1, lt_of_lt_of_le i.2 hs⟩ → ∀ e ∈ M i, Disjoint b.1 e) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          min (need v) (Finset.univ.filter fun i : Fin s => v ∈ A ⟨i.1, lt_of_lt_of_le i.2 hs⟩).card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion M).card) by
    obtain ⟨M, hsub, hmatch, hdisjB, hpdisj, hcov⟩ := hstep k le_rfl
    let N0 : Fin k → Finset Block13 := fun c => M (ord.symm c)
    refine ⟨N0, fun c => hsub (ord.symm c), fun c => hmatch (ord.symm c), ?_, ?_, ?_⟩
    · intro b e he
      refine hdisjB (ord.symm (c3 b)) b ?_ e he
      simp
    · intro c₁ c₂ hne; exact hpdisj (ord.symm c₁) (ord.symm c₂) (fun h => hne (ord.symm.injective h))
    · intro v
      have hv := hcov v
      have hmin : min (need v) (Finset.univ.filter fun i : Fin k => v ∈ A i).card = need v :=
        min_eq_left (hneed v)
      have hunion : Finset.univ.biUnion N0 = Finset.univ.biUnion M := by
        ext e; simp only [mem_biUnion, mem_univ, true_and, N0]
        exact ⟨fun ⟨c, hc⟩ => ⟨ord.symm c, hc⟩, fun ⟨i, hi⟩ => ⟨ord i, by simpa only [Equiv.symm_apply_apply] using hi⟩⟩
      rw [hunion]
      have hfilt : (Finset.univ.filter fun i : Fin k => v ∈ A ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) =
          (Finset.univ.filter fun i : Fin k => v ∈ A i) := rfl
      rw [hfilt] at hv
      omega
  intro s
  induction s with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
           fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => by simp⟩
  | succ s ih =>
    intro hsk
    obtain ⟨M, hsub, hmatch, hdisjB, hpdisj, hcov⟩ := ih (by omega)
    let t : Fin k := ⟨s, by omega⟩
    let usedE : Finset Block13 := Finset.univ.biUnion M
    let mdegPrev : Fin 13 → ℕ := fun v =>
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let AtDyn : Finset (Fin 13) := (A t).filter fun v => mdegPrev v < need v
    let Bset : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = ord t).biUnion id
    let Eavail : Finset Block13 := (L2 \ usedE).filter fun e => Disjoint e Bset
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hEavailD : ∀ e ∈ Eavail, Disjoint e Bset := fun e he => (mem_filter.mp he).2
    let V := {v : Fin 13 // v ∉ Bset}
    let G : SimpleGraph V :=
      { Adj := fun x y => ({x.1, y.1} : Block13) ∈ Eavail
        symm := ⟨fun x y h => by rwa [Finset.pair_comm]⟩
        loopless := ⟨fun x h => by
          have h2 := hEavail2 _ h
          rw [Finset.pair_eq_singleton, card_singleton] at h2
          omega⟩ }
    have hAT_sub : ∀ v ∈ AtDyn, v ∉ Bset := by
      intro v hv hvB
      have hvA : v ∈ A t := (mem_filter.mp hv).1
      obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hvB
      obtain ⟨_, hb3', hc3⟩ := mem_filter.mp hb
      exact hforb t v hvA ⟨b, hb3'⟩ hc3 hvb
    let T_S : Finset V := Finset.univ.filter fun x : V => x.1 ∈ AtDyn
    have hT_card : T_S.card = AtDyn.card := by
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => (mem_filter.mp hx).2)
        (fun x _ y _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hAT_sub v hv⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)
    have hdeg_eq : ∀ x : V, (Eavail.filter fun e => x.1 ∈ e).card = G.degree x := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij
        (fun e he =>
          let hpos : (e.erase x.1).Nonempty := Finset.card_pos.mp (by
            rw [card_erase_of_mem (mem_filter.mp he).2, hEavail2 e (mem_filter.mp he).1]; decide)
          ⟨hpos.choose, Finset.disjoint_left.mp (hEavailD e (mem_filter.mp he).1)
            (mem_erase.mp hpos.choose_spec).2⟩)
        (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_) (fun y hy => ?_)
      · have hpos : (e.erase x.1).Nonempty := Finset.card_pos.mp (by
          rw [card_erase_of_mem (mem_filter.mp he).2, hEavail2 e (mem_filter.mp he).1]; decide)
        let y := hpos.choose
        have hy_er : y ∈ e.erase x.1 := hpos.choose_spec
        obtain ⟨hyx, hye⟩ := mem_erase.mp hy_er
        have he_eq : e = {x.1, y} := by
          have hsub : ({x.1, y} : Block13) ⊆ e := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz
            · exact (mem_filter.mp he).2
            · rw [mem_singleton.mp hz]; exact hye
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hyx.symm, hEavail2 e (mem_filter.mp he).1])).symm
        rw [SimpleGraph.mem_neighborFinset]
        change ({x.1, y} : Block13) ∈ Eavail
        exact he_eq ▸ (mem_filter.mp he).1
      · have hpos1 : (e₁.erase x.1).Nonempty := Finset.card_pos.mp (by
          rw [card_erase_of_mem (mem_filter.mp he₁).2, hEavail2 e₁ (mem_filter.mp he₁).1]; decide)
        have hpos2 : (e₂.erase x.1).Nonempty := Finset.card_pos.mp (by
          rw [card_erase_of_mem (mem_filter.mp he₂).2, hEavail2 e₂ (mem_filter.mp he₂).1]; decide)
        have hy1 := hpos1.choose_spec
        have hy2 := hpos2.choose_spec
        have hval : hpos1.choose = hpos2.choose := congrArg Subtype.val h
        have he1 : e₁ = {x.1, hpos1.choose} := (Finset.eq_of_subset_of_card_le
          (fun z hz => by
            rcases mem_insert.mp hz with rfl | hz
            · exact (mem_filter.mp he₁).2
            · rw [mem_singleton.mp hz]; exact (mem_erase.mp hy1).2)
          (by rw [card_pair (mem_erase.mp hy1).1.symm, hEavail2 e₁ (mem_filter.mp he₁).1])).symm
        have he2 : e₂ = {x.1, hpos2.choose} := (Finset.eq_of_subset_of_card_le
          (fun z hz => by
            rcases mem_insert.mp hz with rfl | hz
            · exact (mem_filter.mp he₂).2
            · rw [mem_singleton.mp hz]; exact (mem_erase.mp hy2).2)
          (by rw [card_pair (mem_erase.mp hy2).1.symm, hEavail2 e₂ (mem_filter.mp he₂).1])).symm
        rw [he1, he2, hval]
      · have hadj : ({x.1, y.1} : Block13) ∈ Eavail := (SimpleGraph.mem_neighborFinset G x y).mp hy
        have hxy : x.1 ≠ y.1 := fun h => by
          have h2 := hEavail2 _ hadj
          rw [h, Finset.pair_eq_singleton, card_singleton] at h2; omega
        refine ⟨{x.1, y.1}, mem_filter.mpr ⟨hadj, mem_insert_self _ _⟩, Subtype.ext ?_⟩
        have hpos : (({x.1, y.1} : Block13).erase x.1).Nonempty := Finset.card_pos.mp (by
          rw [card_erase_of_mem (mem_insert_self _ _), hEavail2 _ hadj]; decide)
        have hspec := hpos.choose_spec
        obtain ⟨hne, hmem⟩ := mem_erase.mp hspec
        rcases mem_insert.mp hmem with h1 | h2
        · exact absurd h1 hne
        · exact mem_singleton.mp h2
    have hdegT : ∀ x ∈ T_S, T_S.card ≤ G.degree x := by
      intro x hx
      have hvDyn : x.1 ∈ AtDyn := (mem_filter.mp hx).2
      obtain ⟨hvA, hvlt⟩ := mem_filter.mp hvDyn
      rw [← hdeg_eq x, hT_card]
      let Egood := (L.filter fun e => e.card = 2 ∧ x.1 ∈ e).filter fun e =>
        ∀ b : ↑L3, c3 b = ord t → Disjoint e b.1
      have hsub_ev : Egood \ usedE ⊆ Eavail.filter fun e => x.1 ∈ e := by
        intro e he
        obtain ⟨heG, hnu⟩ := mem_sdiff.mp he
        obtain ⟨he2x, hdisj⟩ := mem_filter.mp heG
        obtain ⟨heL, he2, hxe⟩ := mem_filter.mp he2x
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, he2⟩, hnu⟩, ?_⟩, hxe⟩
        rw [Finset.disjoint_left]
        intro z hze hzB
        obtain ⟨b, hb, hzb⟩ := mem_biUnion.mp hzB
        obtain ⟨_, hb3', hc3⟩ := mem_filter.mp hb
        exact Finset.disjoint_left.mp (hdisj ⟨b, hb3'⟩ hc3) hze hzb
      have hcard_sdiff : Egood.card - mdegPrev x.1 ≤ (Egood \ usedE).card := by
        have h1 : (Egood ∩ usedE).card ≤ mdegPrev x.1 := by
          refine card_le_card fun e he => ?_
          obtain ⟨heG, heU⟩ := mem_inter.mp he
          exact mem_inter.mpr ⟨(mem_filter.mp heG).1, heU⟩
        have h2 := card_sdiff_add_card_inter Egood usedE
        omega
      have hmdeg_le1 : mdegPrev x.1 ≤ need x.1 - 1 := by omega
      have hmdeg_le2 : mdegPrev x.1 ≤
          (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧
            ∀ b : ↑L3, c3 b = ord t' → x.1 ∉ b.1).card := by
        let Ix := (L.filter fun e => e.card = 2 ∧ x.1 ∈ e) ∩ usedE
        have hex : ∀ e ∈ Ix, ∃ i : Fin s, e ∈ M i := by
          intro e he
          exact mem_biUnion.mp (mem_inter.mp he).2 |> fun ⟨i, _, hi⟩ => ⟨i, hi⟩
        choose fi hfi using hex
        let g : Block13 → Fin k := fun e => if h : e ∈ Ix then ⟨(fi e h).1, by omega⟩ else t
        have hto : ∀ e ∈ Ix, g e ∈ Finset.univ.filter (fun t' : Fin k => t'.1 < t.1 ∧
            ∀ b : ↑L3, c3 b = ord t' → x.1 ∉ b.1) := by
          intro e he
          simp only [g, dif_pos he, mem_filter, mem_univ, true_and]
          refine ⟨(fi e he).2, fun b hb hxb => ?_⟩
          have hdisj := hdisjB (fi e he) b hb e (hfi e he)
          exact Finset.disjoint_left.mp hdisj hxb (mem_filter.mp (mem_inter.mp he).1).2.2
        have hinj : Set.InjOn g (Ix : Set Block13) := by
          intro e₁ he₁ e₂ he₂ heq
          simp only [mem_coe] at he₁ he₂
          simp only [g, dif_pos he₁, dif_pos he₂] at heq
          have hi_eq : fi e₁ he₁ = fi e₂ he₂ := Fin.ext (congrArg (fun z : Fin k => z.1) heq)
          by_contra hne
          have h1 : e₁ ∈ M (fi e₁ he₁) := hfi e₁ he₁
          have h2 : e₂ ∈ M (fi e₁ he₁) := hi_eq ▸ hfi e₂ he₂
          have hdisj := hmatch (fi e₁ he₁) e₁ h1 e₂ h2 hne
          exact Finset.disjoint_left.mp hdisj
            (mem_filter.mp (mem_inter.mp he₁).1).2.2
            (mem_filter.mp (mem_inter.mp he₂).1).2.2
        exact Finset.card_le_card_of_injOn g hto hinj
      have hAt_le : AtDyn.card ≤ (A t).card := card_le_card (filter_subset _ _)
      have hcapx : (A t).card + min
          (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧
            ∀ b : ↑L3, c3 b = ord t' → x.1 ∉ b.1).card
          (need x.1 - 1) ≤ Egood.card := hcap t x.1 hvA
      have hsub_le : (Egood \ usedE).card ≤ (Eavail.filter fun e => x.1 ∈ e).card := card_le_card hsub_ev
      omega
    obtain ⟨Msub, hMmatch, hMcov⟩ := E19H44Tutte.small_T_matching G T_S hdegT
    have hextr := extract_matching_from_subgraph hEavail2 G (fun _ _ => Iff.rfl) Msub hMmatch
    dsimp only at hextr
    obtain ⟨hMs_sub, hMs_disjS, hMs_match, _, _⟩ := hextr
    let Ms : Finset Block13 := Eavail.filter fun e => ∃ u w : V, Msub.Adj u w ∧ e = {u.1, w.1}
    have hMs_cov : ∀ x : V, x ∈ Msub.verts → ∃ e ∈ Ms, x.1 ∈ e := by
      intro x hx
      obtain ⟨y, hadj, _⟩ := hMmatch hx
      exact ⟨{x.1, y.1}, mem_filter.mpr ⟨Msub.adj_sub hadj, x, y, hadj, rfl⟩, mem_insert_self _ _⟩
    let M' : Fin (s + 1) → Finset Block13 := fun i =>
      if h : i.1 < s then M ⟨i.1, h⟩ else Ms
    have hMs_L2 : Ms ⊆ L2 := fun e he => (mem_sdiff.mp (mem_filter.mp (hMs_sub he)).1).1
    have hMs_disj_used : Disjoint Ms usedE := by
      rw [Finset.disjoint_left]
      intro e he
      exact (mem_sdiff.mp (mem_filter.mp (hMs_sub he)).1).2
    have hMs_disjB : ∀ b : ↑L3, c3 b = ord t → ∀ e ∈ Ms, Disjoint b.1 e := by
      intro b hb e he
      have heD := hMs_disjS e he
      rw [Finset.disjoint_left]
      intro v hvb hve
      exact Finset.disjoint_left.mp heD hve (mem_biUnion.mpr ⟨b.1, mem_filter.mpr ⟨b.2, b.2, hb⟩, hvb⟩)
    refine ⟨M', ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.1 < s
      · simp only [M', dif_pos hi]; exact hsub ⟨i.1, hi⟩
      · simp only [M', dif_neg hi]; exact hMs_L2
    · intro i
      by_cases hi : i.1 < s
      · simp only [M', dif_pos hi]; exact hmatch ⟨i.1, hi⟩
      · simp only [M', dif_neg hi]; exact hMs_match
    · intro i b hb e he
      by_cases hi : i.1 < s
      · simp only [M', dif_pos hi] at he
        exact hdisjB ⟨i.1, hi⟩ b hb e he
      · simp only [M', dif_neg hi] at he
        have his : i.1 = s := by omega
        have hb' : c3 b = ord t := by
          have : (⟨i.1, lt_of_lt_of_le i.2 hsk⟩ : Fin k) = t := Fin.ext his
          rwa [this] at hb
        exact hMs_disjB b hb' e he
    · intro i j hij
      by_cases hi : i.1 < s <;> by_cases hj : j.1 < s
      · simp only [M', dif_pos hi, dif_pos hj]
        exact hpdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (fun z : Fin s => z.1) h)))
      · simp only [M', dif_pos hi, dif_neg hj]
        exact hMs_disj_used.symm.mono_left (subset_biUnion_of_mem M (mem_univ (⟨i.1, hi⟩ : Fin s)))
      · simp only [M', dif_neg hi, dif_pos hj]
        exact hMs_disj_used.mono_right (subset_biUnion_of_mem M (mem_univ (⟨j.1, hj⟩ : Fin s)))
      · exfalso; exact hij (Fin.ext (by omega))
    · intro v
      have hunion' : Finset.univ.biUnion M' = usedE ∪ Ms := by
        ext e
        simp only [mem_biUnion, mem_univ, true_and, mem_union, usedE]
        constructor
        · rintro ⟨i, hi⟩
          by_cases h : i.1 < s
          · left; simp only [M', dif_pos h] at hi; exact ⟨⟨i.1, h⟩, hi⟩
          · right; simp only [M', dif_neg h] at hi; exact hi
        · rintro (⟨i, hi⟩ | he)
          · refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
            simp only [M', dif_pos i.2]; exact hi
          · refine ⟨⟨s, Nat.lt_succ_self s⟩, ?_⟩
            simp only [M', dif_neg (lt_irrefl s)]; exact he
      have hcnt_step : (Finset.univ.filter fun i : Fin (s + 1) => v ∈ A ⟨i.1, lt_of_lt_of_le i.2 hsk⟩).card =
          (Finset.univ.filter fun i : Fin s => v ∈ A ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hsk)⟩).card +
            (if v ∈ A t then 1 else 0) := by
        let F1 := Finset.univ.filter fun i : Fin (s + 1) => v ∈ A ⟨i.1, lt_of_lt_of_le i.2 hsk⟩
        let F0 := Finset.univ.filter fun i : Fin s => v ∈ A ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hsk)⟩
        let emb : Fin s ↪ Fin (s + 1) := ⟨fun i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩,
          fun a b h => Fin.ext (congrArg (fun z : Fin (s + 1) => z.1) h)⟩
        have hF1_eq : F1 = F0.map emb ∪ (if v ∈ A t then {⟨s, Nat.lt_succ_self s⟩} else ∅) := by
          ext i
          simp only [F1, F0, emb, mem_filter, mem_univ, true_and, mem_union, mem_map, Function.Embedding.coeFn_mk]
          by_cases his : i.1 < s
          · constructor
            · intro hv; left; exact ⟨⟨i.1, his⟩, hv, Fin.ext rfl⟩
            · rintro (⟨j, hj, rfl⟩ | h2)
              · exact hj
              · split_ifs at h2 with hAt
                · rw [mem_singleton] at h2
                  have hval : i.1 = s := congrArg (fun z : Fin (s + 1) => z.1) h2
                  omega
                · exact absurd h2 (notMem_empty _)
          · have heq : i = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; have := i.2; omega)
            subst heq
            constructor
            · intro hv; right; rw [if_pos hv]; exact mem_singleton_self _
            · rintro (⟨j, _, hj⟩ | h2)
              · have hje : j.1 = s := congrArg (fun z : Fin (s + 1) => z.1) hj
                have := j.2; omega
              · split_ifs at h2 with hAt
                · exact hAt
                · exact absurd h2 (notMem_empty _)
        have hdisjF : Disjoint (F0.map emb) (if v ∈ A t then {⟨s, Nat.lt_succ_self s⟩} else ∅) := by
          split_ifs
          · rw [Finset.disjoint_singleton_right, mem_map]
            rintro ⟨j, _, hj⟩
            have hje : j.1 = s := congrArg (fun z : Fin (s + 1) => z.1) hj
            have := j.2; omega
          · exact disjoint_empty_right _
        change F1.card = F0.card + (if v ∈ A t then 1 else 0)
        rw [hF1_eq, card_union_of_disjoint hdisjF, card_map]
        split_ifs <;> simp
      have hcard_union :
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Ms)).card =
          mdegPrev v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Ms).card := by
        rw [inter_union_distrib_left]
        exact card_union_of_disjoint (hMs_disj_used.symm.mono inter_subset_right inter_subset_right)
      rw [hunion', hcard_union, hcnt_step]
      have hprev : min (need v) (Finset.univ.filter fun i : Fin s => v ∈ A ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hsk)⟩).card ≤
          mdegPrev v := hcov v
      by_cases hsat : need v ≤ mdegPrev v
      · omega
      · by_cases hvA : v ∈ A t
        · have hvDyn : v ∈ AtDyn := mem_filter.mpr ⟨hvA, by omega⟩
          have hxT : (⟨v, hAT_sub v hvDyn⟩ : V) ∈ T_S := mem_filter.mpr ⟨mem_univ _, hvDyn⟩
          obtain ⟨e, heMs, hve⟩ := hMs_cov ⟨v, hAT_sub v hvDyn⟩ (hMcov _ hxT)
          have heL2 : e ∈ L2 := hMs_L2 heMs
          obtain ⟨heL, he2⟩ := mem_filter.mp heL2
          have hpos : 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Ms).card :=
            Finset.card_pos.mpr ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨heL, he2, hve⟩, heMs⟩⟩
          rw [if_pos hvA]; omega
        · rw [if_neg hvA]; omega

lemma exists_balanced_ordered_schedule {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (hfeas : ∀ i : Fin m, need i + (forbid i).card ≤ k) :
    ∃ (S : Fin m → Finset (Fin k)) (ord : Fin k ≃ Fin k),
      (∀ i, (S i).card = need i) ∧
      (∀ i, Disjoint (S i) (forbid i)) ∧
      (∀ c₁ c₂ : Fin k,
        (Finset.univ.filter fun i => c₂ ∈ S i).card + 2 ≤ (Finset.univ.filter fun i => c₁ ∈ S i).card →
        (Finset.univ.filter fun i => c₁ ∈ S i).card - (Finset.univ.filter fun i => c₂ ∈ S i).card ≤
          (Finset.univ.filter fun i => c₂ ∈ forbid i).card) ∧
      (∀ t₁ t₂ : Fin k, t₁ ≤ t₂ →
        (Finset.univ.filter fun i => ord t₂ ∈ S i).card ≤
          (Finset.univ.filter fun i => ord t₁ ∈ S i).card) := by
  let Valid := fun S : Fin m → Finset (Fin k) =>
    (∀ i, (S i).card = need i) ∧ (∀ i, Disjoint (S i) (forbid i))
  let energy := fun S : Fin m → Finset (Fin k) =>
    ∑ c : Fin k, (Finset.univ.filter fun i => c ∈ S i).card ^ 2
  have hex0 : ∃ S, Valid S := by
    have h1 : ∀ i : Fin m, ∃ Si : Finset (Fin k), Si.card = need i ∧ Disjoint Si (forbid i) := by
      intro i
      have hcard : need i ≤ (Finset.univ \ forbid i).card := by
        have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) (forbid i)
        rw [univ_inter, card_univ, Fintype.card_fin] at hsd
        have := hfeas i; omega
      obtain ⟨Si, hsub, hsc⟩ := Finset.exists_subset_card_eq hcard
      refine ⟨Si, hsc, Finset.disjoint_left.mpr fun c hc hcf => (mem_sdiff.mp (hsub hc)).2 hcf⟩
    choose S hSc hSd using h1
    exact ⟨S, hSc, hSd⟩
  let P : ℕ → Prop := fun E => ∃ S, Valid S ∧ energy S = E
  have hPex : ∃ E, P E := by
    obtain ⟨S, hS⟩ := hex0
    exact ⟨energy S, S, hS, rfl⟩
  obtain ⟨S, ⟨hSc, hSd⟩, hSE⟩ := Nat.find_spec hPex
  have hmin : ∀ S', Valid S' → energy S ≤ energy S' := fun S' hS' => by
    rw [hSE]; exact Nat.find_min' hPex ⟨S', hS', rfl⟩
  obtain ⟨ord, hord⟩ := exists_antitone_perm k (fun c => (Finset.univ.filter fun i => c ∈ S i).card)
  refine ⟨S, ord, hSc, hSd, ?_, hord⟩
  intro c₁ c₂ hgap
  let A1 := Finset.univ.filter fun i : Fin m => c₁ ∈ S i
  let A2 := Finset.univ.filter fun i : Fin m => c₂ ∈ S i
  have hsub : A1 \ A2 ⊆ Finset.univ.filter fun i : Fin m => c₂ ∈ forbid i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_sdiff.mp hi
    have hc1i : c₁ ∈ S i := (mem_filter.mp hi1).2
    have hc2i : c₂ ∉ S i := fun h => hi2 (mem_filter.mpr ⟨mem_univ i, h⟩)
    rw [mem_filter]
    refine ⟨mem_univ i, ?_⟩
    by_contra hnf
    have hc12 : c₁ ≠ c₂ := fun h => hc2i (h ▸ hc1i)
    let S' : Fin m → Finset (Fin k) := fun j =>
      if j = i then insert c₂ ((S i).erase c₁) else S j
    have hV' : Valid S' := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · by_cases hji : j = i
        · subst hji
          simp only [S', if_pos rfl]
          have hc2ne : c₂ ∉ (S j).erase c₁ := fun h => hc2i (mem_erase.mp h).2
          rw [card_insert_of_notMem hc2ne, card_erase_of_mem hc1i, hSc j]
          have hpos : 0 < (S j).card := Finset.card_pos.mpr ⟨c₁, hc1i⟩
          rw [hSc j] at hpos; omega
        · simp only [S', if_neg hji]; exact hSc j
      · by_cases hji : j = i
        · subst hji
          simp only [S', if_pos rfl]
          rw [Finset.disjoint_insert_left]
          exact ⟨hnf, (hSd j).mono_left (erase_subset c₁ (S j))⟩
        · simp only [S', if_neg hji]; exact hSd j
    have hload_eq : ∀ c : Fin k,
        (Finset.univ.filter fun j => c ∈ S' j).card =
        if c = c₁ then A1.card - 1 else if c = c₂ then A2.card + 1 else
        (Finset.univ.filter fun j => c ∈ S j).card := by
      intro c
      by_cases hcc1 : c = c₁
      · subst hcc1
        rw [if_pos rfl]
        have heq : (Finset.univ.filter fun j => c ∈ S' j) = A1.erase i := by
          ext j
          simp only [A1, S', mem_filter, mem_erase, mem_univ, true_and]
          by_cases hji : j = i
          · subst hji; simp [hc12]
          · simp [hji]
        rw [heq, card_erase_of_mem hi1]
      · by_cases hcc2 : c = c₂
        · subst hcc2
          rw [if_neg hcc1, if_pos rfl]
          have heq : (Finset.univ.filter fun j => c ∈ S' j) = insert i A2 := by
            ext j
            simp only [A2, S', mem_filter, mem_insert, mem_univ, true_and]
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          rw [heq, card_insert_of_notMem hi2]
        · rw [if_neg hcc1, if_neg hcc2]
          congr 1; ext j
          simp only [S', mem_filter, mem_univ, true_and]
          by_cases hji : j = i
          · subst hji; simp [hcc1, hcc2]
          · simp [hji]
    have hsum_diff : energy S' + (A1.card ^ 2 + A2.card ^ 2) =
        energy S + ((A1.card - 1) ^ 2 + (A2.card + 1) ^ 2) := by
      let f := fun c : Fin k => (Finset.univ.filter fun j => c ∈ S j).card ^ 2
      let f' := fun c : Fin k => (Finset.univ.filter fun j => c ∈ S' j).card ^ 2
      have h1 : energy S = f c₁ + f c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, f c := by
        change ∑ c : Fin k, f c = _
        rw [← add_sum_erase Finset.univ f (mem_univ c₁)]
        rw [← add_sum_erase (Finset.univ.erase c₁) f (mem_erase.mpr ⟨hc12.symm, mem_univ c₂⟩)]
        ring
      have h2 : energy S' = f' c₁ + f' c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, f' c := by
        change ∑ c : Fin k, f' c = _
        rw [← add_sum_erase Finset.univ f' (mem_univ c₁)]
        rw [← add_sum_erase (Finset.univ.erase c₁) f' (mem_erase.mpr ⟨hc12.symm, mem_univ c₂⟩)]
        ring
      have hrest : ∑ c ∈ (Finset.univ.erase c₁).erase c₂, f' c =
          ∑ c ∈ (Finset.univ.erase c₁).erase c₂, f c := by
        refine sum_congr rfl fun c hc => ?_
        have hnc2 : c ≠ c₂ := (mem_erase.mp hc).1
        have hnc1 : c ≠ c₁ := (mem_erase.mp (mem_erase.mp hc).2).1
        simp only [f, f', hload_eq c, if_neg hnc1, if_neg hnc2]
      have hfc1 : f' c₁ = (A1.card - 1) ^ 2 := by dsimp only [f']; rw [hload_eq c₁, if_pos rfl]
      have hfc2 : f' c₂ = (A2.card + 1) ^ 2 := by dsimp only [f']; rw [hload_eq c₂, if_neg hc12.symm, if_pos rfl]
      have hfc1s : f c₁ = A1.card ^ 2 := rfl
      have hfc2s : f c₂ = A2.card ^ 2 := rfl
      rw [h1, h2, hrest, hfc1, hfc2, hfc1s, hfc2s]; ring
    have hle := hmin S' hV'
    have hA1_pos : 1 ≤ A1.card := by change A2.card + 2 ≤ A1.card at hgap; omega
    have hgap' : A2.card + 2 ≤ A1.card := hgap
    have hsq : (A1.card - 1) ^ 2 + (A2.card + 1) ^ 2 < A1.card ^ 2 + A2.card ^ 2 := by
      zify [hA1_pos]
      nlinarith
    omega
  have hsdiff : A1.card - A2.card ≤ (A1 \ A2).card := by
    have h1 := card_sdiff_add_card_inter A1 A2
    have h2 : (A1 ∩ A2).card ≤ A2.card := card_le_card inter_subset_right
    omega
  exact hsdiff.trans (card_le_card hsub)

lemma balanced_schedule_params {k m : ℕ} (hk : 0 < k)
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (S : Fin m → Finset (Fin k)) (ord : Fin k ≃ Fin k)
    (hSc : ∀ i, (S i).card = need i)
    (hbal : ∀ c₁ c₂ : Fin k,
      (Finset.univ.filter fun i => c₂ ∈ S i).card + 2 ≤ (Finset.univ.filter fun i => c₁ ∈ S i).card →
      (Finset.univ.filter fun i => c₁ ∈ S i).card - (Finset.univ.filter fun i => c₂ ∈ S i).card ≤
        (Finset.univ.filter fun i => c₂ ∈ forbid i).card)
    (hord : ∀ t₁ t₂ : Fin k, t₁ ≤ t₂ →
      (Finset.univ.filter fun i => ord t₂ ∈ S i).card ≤
        (Finset.univ.filter fun i => ord t₁ ∈ S i).card) :
    let load := fun c : Fin k => (Finset.univ.filter fun i => c ∈ S i).card
    let M := load (ord ⟨0, hk⟩)
    let q := (Finset.univ.filter fun t : Fin k => load (ord t) = M).card
    let r := (Finset.univ.filter fun t : Fin k => load (ord t) + 1 = M).card
    let s := (Finset.univ.filter fun t : Fin k => load (ord t) + 2 ≤ M).card
    let D := ∑ t ∈ Finset.univ.filter (fun t : Fin k => load (ord t) + 2 ≤ M), (M - load (ord t))
    M ≤ m ∧ 1 ≤ q ∧ q + r + s = k ∧
    k * M = (∑ i : Fin m, need i) + r + D ∧
    2 * s ≤ D ∧ D ≤ ∑ i : Fin m, (forbid i).card ∧ D ≤ s * M ∧ (s = 0 → D = 0) ∧
    (∀ t : Fin k, load (ord t) ≤ M) ∧
    (∀ t : Fin k, q ≤ t.1 → load (ord t) + 1 ≤ M) := by
  intro load M q r s D
  have hleM : ∀ t : Fin k, load (ord t) ≤ M := fun t => hord ⟨0, hk⟩ t (Fin.mk_le_mk.mpr (Nat.zero_le t.1))
  have hMm : M ≤ m := by
    calc M ≤ (Finset.univ : Finset (Fin m)).card := card_le_card (filter_subset _ _)
      _ = m := by simp
  have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, hk⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hsum_load : ∑ t : Fin k, load (ord t) = ∑ i : Fin m, need i := by
    have h1 : ∑ t : Fin k, load (ord t) = ∑ c : Fin k, load c :=
      Finset.sum_equiv ord (fun _ => by simp) (fun _ _ => rfl)
    rw [h1]
    have h2 : ∀ c : Fin k, load c = ∑ i : Fin m, if c ∈ S i then 1 else 0 := fun c => by
      simp only [load, sum_boole, Nat.cast_id]
    simp_rw [h2]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter, hSc i]
  let Q := Finset.univ.filter fun t : Fin k => load (ord t) = M
  let R := Finset.univ.filter fun t : Fin k => load (ord t) + 1 = M
  let Sset := Finset.univ.filter fun t : Fin k => load (ord t) + 2 ≤ M
  have hqrs : q + r + s = k := by
    have hpart : ∀ t : Fin k, (1 : ℕ) =
        (if load (ord t) = M then 1 else 0) +
        (if load (ord t) + 1 = M then 1 else 0) +
        (if load (ord t) + 2 ≤ M then 1 else 0) := by
      intro t
      have := hleM t
      by_cases h1 : load (ord t) = M
      · have h2 : ¬ load (ord t) + 1 = M := by omega
        have h3 : ¬ load (ord t) + 2 ≤ M := by omega
        simp [h1, h2, h3]
      · by_cases h2 : load (ord t) + 1 = M
        · have h3 : ¬ load (ord t) + 2 ≤ M := by omega
          simp [h1, h2, h3]
        · have h3 : load (ord t) + 2 ≤ M := by omega
          simp [h1, h2, h3]
    have hk1 : (∑ _t : Fin k, (1 : ℕ)) = k := by simp
    rw [← hk1, sum_congr rfl (fun t _ => hpart t)]
    simp only [sum_add_distrib, sum_boole, Nat.cast_id]
    rfl
  have hkM : k * M = (∑ i : Fin m, need i) + r + D := by
    have h1 : ∑ t : Fin k, (M - load (ord t)) + ∑ t : Fin k, load (ord t) = k * M := by
      rw [← sum_add_distrib]
      have hcongr : ∀ t : Fin k, (M - load (ord t)) + load (ord t) = M := fun t =>
        Nat.sub_add_cancel (hleM t)
      rw [sum_congr rfl (fun t _ => hcongr t), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : ∑ t : Fin k, (M - load (ord t)) = r + D := by
      have hpart : ∀ t : Fin k, M - load (ord t) =
          (if load (ord t) + 1 = M then 1 else 0) +
          (if load (ord t) + 2 ≤ M then M - load (ord t) else 0) := by
        intro t
        have := hleM t
        by_cases h1 : load (ord t) = M
        · have h2 : ¬ load (ord t) + 1 = M := by omega
          have h3 : ¬ load (ord t) + 2 ≤ M := by omega
          simp [h1, h2, h3]
        · by_cases h2 : load (ord t) + 1 = M
          · have h3 : ¬ load (ord t) + 2 ≤ M := by omega
            simp [h2, h3]; omega
          · have h3 : load (ord t) + 2 ≤ M := by omega
            simp [h2, h3]
      rw [sum_congr rfl (fun t _ => hpart t), sum_add_distrib]
      have hA : (∑ t : Fin k, if load (ord t) + 1 = M then 1 else 0) = r := by
        rw [sum_boole, Nat.cast_id]
      have hB : (∑ t : Fin k, if load (ord t) + 2 ≤ M then M - load (ord t) else 0) = D := by
        rw [← sum_filter]
      rw [hA, hB]
    omega
  have h2s : 2 * s ≤ D := by
    have hterm : ∀ t ∈ Sset, 2 ≤ M - load (ord t) := fun t ht => by
      have := (mem_filter.mp ht).2; omega
    calc 2 * s = ∑ _t ∈ Sset, 2 := by simp [s, Sset, mul_comm]
      _ ≤ D := sum_le_sum hterm
  have hDF : D ≤ ∑ i : Fin m, (forbid i).card := by
    have hterm : ∀ t ∈ Sset, M - load (ord t) ≤ (Finset.univ.filter fun i => ord t ∈ forbid i).card :=
      fun t ht => hbal (ord ⟨0, hk⟩) (ord t) (mem_filter.mp ht).2
    calc D ≤ ∑ t ∈ Sset, (Finset.univ.filter fun i => ord t ∈ forbid i).card := sum_le_sum hterm
      _ ≤ ∑ t : Fin k, (Finset.univ.filter fun i => ord t ∈ forbid i).card :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ c : Fin k, (Finset.univ.filter fun i => c ∈ forbid i).card :=
        Finset.sum_equiv ord (fun _ => by simp) (fun _ _ => rfl)
      _ = ∑ i : Fin m, (forbid i).card := by
        have h2 : ∀ c : Fin k, (Finset.univ.filter fun i => c ∈ forbid i).card =
            ∑ i : Fin m, if c ∈ forbid i then 1 else 0 := fun c => by simp [sum_boole]
        simp_rw [h2]; rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
  have hDsM : D ≤ s * M := by
    calc D ≤ ∑ _t ∈ Sset, M := sum_le_sum fun t _ => Nat.sub_le M _
      _ = s * M := by simp [s, Sset]
  have hs0 : s = 0 → D = 0 := fun h => by
    have hempty : Sset = ∅ := card_eq_zero.mp h
    simp [D, Sset, hempty]
  have hge_q : ∀ t : Fin k, q ≤ t.1 → load (ord t) + 1 ≤ M := by
    intro t hqt
    by_contra hlt
    have hEq : load (ord t) = M := by have := hleM t; omega
    have hsub : (Finset.univ.filter fun t' : Fin k => t'.1 ≤ t.1) ⊆ Q := by
      intro t' ht'
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h1 : load (ord t) ≤ load (ord t') := hord t' t (mem_filter.mp ht').2
      have h2 := hleM t'
      omega
    have hcard_le : (Finset.univ.filter fun t' : Fin k => t'.1 ≤ t.1).card = t.1 + 1 := by
      refine (Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_range.mpr (by have := (mem_filter.mp hx).2; omega))
        (fun x _ y _ h => Fin.ext h)
        (fun n hn => ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.succ_le_of_lt t.2)⟩,
          mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)⟩, rfl⟩)).trans (card_range _)
    have hle := card_le_card hsub
    rw [hcard_le] at hle
    change t.1 + 1 ≤ q at hle
    omega
  exact ⟨hMm, hq1, hqrs, hkM, h2s, hDF, hDsM, hs0, hleM, hge_q⟩

set_option maxHeartbeats 800000 in
lemma extremal_close_of_precover (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    {k : ℕ} (hk12 : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin k → Finset Block13)
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (P : Finset (Fin 13)) (s : Fin 13)
    (hP_targ : ∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 13 - k)
    (hP_strict : ∀ v ∈ P, v ≠ s → ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 12 - k)
    (hstar_w : ∀ u : Fin 13, u ∉ P → ∀ w : Fin 13, w ∉ P → u ≠ w →
      k - 2 < (2 * (L.filter fun b => b.card = 4 ∧ u ∈ b).card + (L.filter fun b => b.card = 3 ∧ u ∈ b).card) +
              (2 * (L.filter fun b => b.card = 4 ∧ w ∈ b).card + (L.filter fun b => b.card = 3 ∧ w ∈ b).card))
    (hno_over : ∀ N : Fin k → Finset Block13,
      let L2 := L.filter fun e => e.card = 2
      let rem := fun (F : Fin k → Finset Block13) (v : Fin 13) =>
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
      let Phi := fun (F : Fin k → Finset Block13) => ∑ v : Fin 13, (rem F v - (13 - k))
      let Valid := fun (F : Fin k → Finset Block13) =>
        (∀ c, F c ⊆ L2) ∧
        (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
        (∀ v ∈ P, rem F v ≤ rem N0 v)
      Valid N →
      (∀ N', Valid N' → 100 * Phi N + (78 - (Finset.univ.biUnion N).card) ≤
        100 * Phi N' + (78 - (Finset.univ.biUnion N').card)) →
      ∀ u : Fin 13, u ∉ P → rem N u ≤ 13 - k) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let rem := fun (F : Fin k → Finset Block13) (v : Fin 13) =>
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
  let Phi := fun (F : Fin k → Finset Block13) => ∑ v : Fin 13, (rem F v - (13 - k))
  let key := fun (F : Fin k → Finset Block13) => 100 * Phi F + (78 - (Finset.univ.biUnion F).card)
  let Valid := fun (F : Fin k → Finset Block13) =>
    (∀ c, F c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
    (∀ v ∈ P, rem F v ≤ rem N0 v)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl⟩
  let Q : ℕ → Prop := fun m => ∃ N, Valid N ∧ key N = m
  have hQex : ∃ m, Q m := ⟨key N0, N0, hV0, rfl⟩
  obtain ⟨N, hVN, hNkey⟩ := Nat.find_spec hQex
  have hNmin : ∀ N', Valid N' → key N ≤ key N' := fun N' hV' => by
    rw [hNkey]; exact Nat.find_min' hQex ⟨N', hV', rfl⟩
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩ := hVN
  have hrem_le : ∀ v : Fin 13, rem N v ≤ 13 - k := by
    intro v
    by_cases hvP : v ∈ P
    · exact (hN_P v hvP).trans (hP_targ v hvP)
    · exact hno_over N ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩ hNmin v hvP
  have hPhi0 : Phi N = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    have := hrem_le v; omega
  have hL2_card : L2.card ≤ 78 := by
    have h78 := count_4_3_eq_78 L hsize hlin hcov hb4
    have hsub : L2.card ≤ L.card := card_le_card (filter_subset (fun e : Block13 => e.card = 2) L)
    omega
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
        (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v ∈ b).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = k := by
    intro v
    let freeC := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    let Cb := Finset.univ.filter fun c : Fin k => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let Cm := Finset.univ.filter fun c : Fin k => ∃ e ∈ N c, v ∈ e
    have hdisj_bm : Disjoint Cb Cm := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc1).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc2).2
      exact Finset.disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hpart : freeC.card + Cb.card + Cm.card = k := by
      have hu : freeC ∪ (Cb ∪ Cm) = Finset.univ := by
        ext c
        simp only [freeC, Cb, Cm, mem_union, mem_filter, mem_univ, true_and]
        by_cases h1 : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
        · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl h1)⟩
        · by_cases h2 : ∃ e ∈ N c, v ∈ e
          · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr h2)⟩
          · refine ⟨fun _ => trivial, fun _ => Or.inl ⟨fun A hA hvA => h1 ⟨A, hA, hvA⟩, fun e he hve => h2 ⟨e, he, hve⟩⟩⟩
      have hd1 : Disjoint freeC (Cb ∪ Cm) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        obtain ⟨hnb, hne⟩ := (mem_filter.mp hc1).2
        rcases mem_union.mp hc2 with h | h
        · obtain ⟨A, hA, hvA⟩ := (mem_filter.mp h).2; exact hnb A hA hvA
        · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h).2; exact hne e heN hve
      have hcard := congrArg Finset.card hu
      rw [card_union_of_disjoint hd1, card_union_of_disjoint hdisj_bm, card_univ, Fintype.card_fin] at hcard
      omega
    have hCb_eq : Cb.card = (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
      let Bv := L3.filter fun b => v ∈ b
      have hbij : Bv.card = Cb.card := by
        refine Finset.card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
          (fun b hb => mem_filter.mpr ⟨mem_univ _, ⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩)
          (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun c hc => ?_)
        · by_contra hne
          exact hc3 ⟨b₁, (mem_filter.mp hb₁).1⟩ ⟨b₂, (mem_filter.mp hb₂).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb₁).2, (mem_filter.mp hb₂).2⟩⟩ heq
        · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩
      rw [← hbij]
      have hsplit : Bv = (L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        ext b; simp only [Bv, L3, mem_filter, mem_union]
        constructor
        · rintro ⟨⟨hbL, hb3⟩, hvb⟩
          have hb4' := hb4 b hbL
          by_cases h4 : b.card = 4
          · exact Or.inl ⟨hbL, h4, hvb⟩
          · exact Or.inr ⟨hbL, by omega, hvb⟩
        · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩)
          · exact ⟨⟨hbL, by omega⟩, hvb⟩
          · exact ⟨⟨hbL, by omega⟩, hvb⟩
      have hd34 : Disjoint (L.filter fun b => b.card = 4 ∧ v ∈ b) (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        rw [Finset.disjoint_left]; intro b h4 h3
        have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
      rw [hsplit, card_union_of_disjoint hd34]
    have hCm_eq : Cm.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex : ∀ c ∈ Cm, ∃ e ∈ Ev, e ∈ N c := by
        intro c hc
        obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
        obtain ⟨heL, he2⟩ := mem_filter.mp (hN_sub c heN)
        exact ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨heL, he2, hve⟩, mem_biUnion.mpr ⟨c, mem_univ c, heN⟩⟩, heN⟩
      choose fe hfeEv hfeN using hex
      refine Finset.card_bij (fun c hc => fe c hc) (fun c hc => hfeEv c hc)
        (fun c₁ hc₁ c₂ hc₂ heq => ?_) (fun e he => ?_)
      · by_contra hne
        exact Finset.disjoint_left.mp (hN_pdisj c₁ c₂ hne) (hfeN c₁ hc₁) (heq ▸ hfeN c₂ hc₂)
      · obtain ⟨he2v, heU⟩ := mem_inter.mp he
        obtain ⟨c, _, heN⟩ := mem_biUnion.mp heU
        have hcCm : c ∈ Cm := mem_filter.mpr ⟨mem_univ c, e, heN, (mem_filter.mp he2v).2.2⟩
        refine ⟨c, hcCm, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hN_match c _ (hfeN c hcCm) e heN hne)
          (mem_filter.mp (mem_inter.mp (hfeEv c hcCm)).1).2.2
          (mem_filter.mp he2v).2.2
    have hfc_eq : freeC.card = (Finset.univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card := rfl
    omega
  have hT_star : ∀ e ∈ (L2 \ Finset.univ.biUnion N),
      e ⊆ Finset.univ.filter (fun v => rem N v = 13 - k) → s ∈ e := by
    intro e he hsubT
    obtain ⟨he2, henu⟩ := mem_sdiff.mp he
    obtain ⟨heL, hec2⟩ := mem_filter.mp he2
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hec2
    by_contra hsne
    have hus : u ≠ s := fun h => hsne (h ▸ mem_insert_self u {w})
    have hws : w ≠ s := fun h => hsne (h ▸ mem_insert_of_mem (mem_singleton_self w))
    have huT : rem N u = 13 - k := (mem_filter.mp (hsubT (mem_insert_self u {w}))).2
    have hwT : rem N w = 13 - k := (mem_filter.mp (hsubT (mem_insert_of_mem (mem_singleton_self w)))).2
    have huP : u ∉ P := fun hu => by
      have h1 := (hN_P u hu).trans (hP_strict u hu hus); omega
    have hwP : w ∉ P := fun hw => by
      have h1 := (hN_P w hw).trans (hP_strict w hw hws); omega
    let freeU := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ f ∈ N c, u ∉ f)
    let freeW := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ f ∈ N c, w ∉ f)
    have hfu : freeU.card + (L.filter fun b => b.card = 4 ∧ u ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
        ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card = k := hfree_card u
    have hfw : freeW.card + (L.filter fun b => b.card = 4 ∧ w ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ w ∈ b).card +
        ((L.filter fun b => b.card = 2 ∧ w ∈ b) ∩ Finset.univ.biUnion N).card = k := hfree_card w
    have h12u := deg_eq_12_gen L hsize hlin hcov hb4 u
    have h12w := deg_eq_12_gen L hsize hlin hcov hb4 w
    have hru : rem N u + ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card =
        (L.filter fun b => b.card = 2 ∧ u ∈ b).card := card_sdiff_add_card_inter _ _
    have hrw : rem N w + ((L.filter fun b => b.card = 2 ∧ w ∈ b) ∩ Finset.univ.biUnion N).card =
        (L.filter fun b => b.card = 2 ∧ w ∈ b).card := card_sdiff_add_card_inter _ _
    have hsw := hstar_w u huP w hwP huw
    have hgt : k < freeU.card + freeW.card := by omega
    have hinter : (freeU ∩ freeW).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := card_union_add_card_inter freeU freeW
      rw [hempty, card_empty, add_zero] at h1
      have h2 : (freeU ∪ freeW).card ≤ k := by
        calc (freeU ∪ freeW).card ≤ (Finset.univ : Finset (Fin k)).card := card_le_card (subset_univ _)
          _ = k := by simp
      omega
    obtain ⟨c0, hc0⟩ := hinter
    obtain ⟨hc0u, hc0w⟩ := mem_inter.mp hc0
    obtain ⟨hnuB, hnuN⟩ := (mem_filter.mp hc0u).2
    obtain ⟨hnwB, hnwN⟩ := (mem_filter.mp hc0w).2
    let N' : Fin k → Finset Block13 := fun c => if c = c0 then insert {u, w} (N c0) else N c
    have hbiU' : Finset.univ.biUnion N' = insert {u, w} (Finset.univ.biUnion N) := by
      ext f
      simp only [mem_biUnion, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨c, hc⟩
        by_cases hcc0 : c = c0
        · subst hcc0
          have hc' : f ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using hc
          rcases mem_insert.mp hc' with rfl | hf
          · exact Or.inl rfl
          · exact Or.inr ⟨c, hf⟩
        · have hc' : f ∈ N c := by simpa only [N', if_neg hcc0] using hc
          exact Or.inr ⟨c, hc'⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by simp only [N', if_pos rfl, mem_insert, true_or]⟩
        · refine ⟨c, ?_⟩
          by_cases hcc0 : c = c0
          · subst hcc0; simp only [N', if_pos rfl]; exact mem_insert_of_mem hc
          · simp only [N', if_neg hcc0]; exact hc
    have hV' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c
        by_cases hcc0 : c = c0
        · subst hcc0; simp only [N', if_pos rfl]; exact insert_subset he2 (hN_sub c)
        · simp only [N', if_neg hcc0]; exact hN_sub c
      · intro c e₁ he₁ e₂ he₂ hne
        by_cases hcc0 : c = c0
        · subst hcc0
          have he₁' : e₁ ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using he₁
          have he₂' : e₂ ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using he₂
          rcases mem_insert.mp he₁' with rfl | h1 <;> rcases mem_insert.mp he₂' with rfl | h2
          · exact absurd rfl hne
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            rcases mem_insert.mp hz1 with rfl | hz1
            · exact hnuN e₂ h2 hz2
            · rw [mem_singleton.mp hz1] at hz2; exact hnwN e₂ h2 hz2
          · rw [Finset.disjoint_right]; intro z hz2 hz1
            rcases mem_insert.mp hz2 with rfl | hz2
            · exact hnuN e₁ h1 hz1
            · rw [mem_singleton.mp hz2] at hz1; exact hnwN e₁ h1 hz1
          · exact hN_match c e₁ h1 e₂ h2 hne
        · exact hN_match c e₁ (by simpa only [N', if_neg hcc0] using he₁)
            e₂ (by simpa only [N', if_neg hcc0] using he₂) hne
      · intro A f hf
        by_cases hcc0 : c3 A = c0
        · have hf' : f ∈ insert ({u, w} : Block13) (N c0) := by
            simpa only [N', hcc0, if_pos rfl] using hf
          rcases mem_insert.mp hf' with rfl | hf1
          · rw [Finset.disjoint_right]; intro z hz hza
            rcases mem_insert.mp hz with rfl | hz
            · exact hnuB A hcc0 hza
            · rw [mem_singleton.mp hz] at hza; exact hnwB A hcc0 hza
          · exact hN_disjB A f (hcc0.symm ▸ hf1)
        · exact hN_disjB A f (by simpa only [N', if_neg hcc0] using hf)
      · intro c₁ c₂ hne
        by_cases h1 : c₁ = c0 <;> by_cases h2 : c₂ = c0
        · exfalso; exact hne (h1.trans h2.symm)
        · subst h1; simp only [N', if_pos rfl, if_neg h2, Finset.disjoint_insert_left]
          exact ⟨fun hmem => henu (mem_biUnion.mpr ⟨c₂, mem_univ _, hmem⟩), hN_pdisj c₁ c₂ hne⟩
        · subst h2; simp only [N', if_neg h1, if_pos rfl, Finset.disjoint_insert_right]
          exact ⟨fun hmem => henu (mem_biUnion.mpr ⟨c₁, mem_univ _, hmem⟩), hN_pdisj c₁ c₂ hne⟩
        · simp only [N', if_neg h1, if_neg h2]; exact hN_pdisj c₁ c₂ hne
      · intro v hvP
        have hrem_le' : rem N' v ≤ rem N v := by
          refine card_le_card (Finset.sdiff_subset_sdiff Subset.rfl ?_)
          rw [hbiU']; exact subset_insert _ _
        exact hrem_le'.trans (hN_P v hvP)
    have hPhi' : Phi N' = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      have h1 : rem N' v ≤ rem N v :=
        card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (by rw [hbiU']; exact subset_insert _ _))
      have h2 := hrem_le v; omega
    have hcard' : (Finset.univ.biUnion N').card = (Finset.univ.biUnion N).card + 1 := by
      rw [hbiU', card_insert_of_notMem henu]
    have hmin' := hNmin N' hV'
    have hbiU_lt : (Finset.univ.biUnion N).card < 78 := by
      have hsub : insert {u, w} (Finset.univ.biUnion N) ⊆ L2 :=
        insert_subset he2 (fun f hf => by obtain ⟨c, _, hc⟩ := mem_biUnion.mp hf; exact hN_sub c hc)
      have := card_le_card hsub
      rw [card_insert_of_notMem henu] at this
      omega
    dsimp only [key] at hmin'
    omega
  refine contradict_hMcore_of_L2 hMcore k c3 N hc3 hN_match hN_disjB ?_ ?_
  · intro v
    have hv : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = rem N v := rfl
    have := hrem_le v; omega
  · intro B hBsub hBne
    let Tset := Finset.univ.filter fun v : Fin 13 => rem N v = 13 - k
    have hno_in_S : ∀ e ∈ (L2 \ Finset.univ.biUnion N), ¬ e ⊆ Tset.erase s := by
      intro e he hsub
      have hse := hT_star e he (hsub.trans (erase_subset s Tset))
      exact (mem_erase.mp (hsub hse)).1 rfl
    have hTsub : Tset ⊆ insert s (Tset.erase s) := fun v hv => by
      by_cases hvs : v = s
      · rw [hvs]; exact mem_insert_self s _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨hvs, hv⟩)
    have hBsubT : B ⊆ Tset := fun v hv => by
      have hv' := (mem_filter.mp (hBsub hv)).2
      have hrv : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = rem N v := rfl
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    exact star_acyclic (L2 \ Finset.univ.biUnion N)
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2)
      (Tset.erase s) hno_in_S s Tset hTsub B hBsubT hBne

set_option maxHeartbeats 1200000 in
lemma overload_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {k : ℕ} (hk12 : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 N : Fin k → Finset Block13)
    (P : Finset (Fin 13))
    (hVN :
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
      (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card))
    (hNmin : ∀ N' : Fin k → Finset Block13,
      ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧
       (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
       (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧
       (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
       (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤
         ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card)) →
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card - (13 - k))) +
        (78 - (Finset.univ.biUnion N).card) ≤
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card - (13 - k))) +
        (78 - (Finset.univ.biUnion N').card))
    {u : Fin 13}
    (hu_over : 14 - k ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card) :
    let rem := fun v : Fin 13 => ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
    let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
    let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let nbrU := Finset.univ.filter fun w : Fin 13 => ({u, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
    let BAD := (P ∪ Finset.univ.filter fun z : Fin 13 => 13 - k ≤ rem z).erase u
    nbrU.card = rem u ∧
    (∀ w ∈ nbrU, rem u + rem w + (2 * d4 u + d3 u) + (2 * d4 w + d3 w) ≤ 24 - k) ∧
    (∀ w ∈ nbrU, (rem u + k - 12 + (2 * d4 u + d3 u)) - (d4 w + d3 w) ≤ (BAD.erase w).card) := by
  intro rem d4 d3 nbrU BAD
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩ := hVN
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  have hL2_card : L2.card ≤ 78 := by
    have h78 := count_4_3_eq_78 L hsize hlin hcov hb4
    have hsub : L2.card ≤ L.card := card_le_card (filter_subset (fun e : Block13 => e.card = 2) L)
    omega
  have hnbrU_card : nbrU.card = rem u := by
    refine Finset.card_bij (fun w _ => ({u, w} : Block13))
      (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun e he => ?_)
    · obtain ⟨he2, hnu⟩ := mem_sdiff.mp (mem_filter.mp hw).2
      obtain ⟨heL, hec2⟩ := mem_filter.mp he2
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2, mem_insert_self u {w}⟩, hnu⟩
    · have hw1ne : w₁ ≠ u := by
        intro rfl
        have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw₁).2).1).2
        rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
      have hw1in : w₁ ∈ ({u, w₂} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
      rcases mem_insert.mp hw1in with h | h
      · exact absurd h hw1ne
      · exact mem_singleton.mp h
    · obtain ⟨he2u, hnu⟩ := mem_sdiff.mp he
      obtain ⟨heL, hec2, hue⟩ := mem_filter.mp he2u
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hec2
      rcases mem_insert.mp hue with rfl | hub
      · exact ⟨b, mem_filter.mpr ⟨mem_univ b, mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, card_pair hab⟩, hnu⟩⟩, rfl⟩
      · have hub' : u = b := mem_singleton.mp hub
        subst hub'
        refine ⟨a, mem_filter.mpr ⟨mem_univ a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, ?_⟩⟩, Finset.pair_comm u a⟩
        · rwa [Finset.pair_comm]
        · exact card_pair hab.symm
        · rwa [Finset.pair_comm]
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
        d4 v + d3 v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = k := by
    intro v
    let freeC := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    let Cb := Finset.univ.filter fun c : Fin k => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let Cm := Finset.univ.filter fun c : Fin k => ∃ e ∈ N c, v ∈ e
    have hdisj_bm : Disjoint Cb Cm := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc1).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc2).2
      exact Finset.disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hpart : freeC.card + Cb.card + Cm.card = k := by
      have hu : freeC ∪ (Cb ∪ Cm) = Finset.univ := by
        ext c
        simp only [freeC, Cb, Cm, mem_union, mem_filter, mem_univ, true_and]
        by_cases h1 : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
        · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl h1)⟩
        · by_cases h2 : ∃ e ∈ N c, v ∈ e
          · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr h2)⟩
          · exact ⟨fun _ => trivial, fun _ => Or.inl ⟨fun A hA hvA => h1 ⟨A, hA, hvA⟩, fun e he hve => h2 ⟨e, he, hve⟩⟩⟩
      have hd1 : Disjoint freeC (Cb ∪ Cm) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        obtain ⟨hnb, hne⟩ := (mem_filter.mp hc1).2
        rcases mem_union.mp hc2 with h | h
        · obtain ⟨A, hA, hvA⟩ := (mem_filter.mp h).2; exact hnb A hA hvA
        · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h).2; exact hne e heN hve
      have hcard := congrArg Finset.card hu
      rw [card_union_of_disjoint hd1, card_union_of_disjoint hdisj_bm, card_univ, Fintype.card_fin] at hcard
      omega
    have hCb_eq : Cb.card = d4 v + d3 v := by
      let Bv := L3.filter fun b => v ∈ b
      have hbij : Bv.card = Cb.card := by
        refine Finset.card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
          (fun b hb => mem_filter.mpr ⟨mem_univ _, ⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩)
          (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun c hc => ?_)
        · by_contra hne
          exact hc3 ⟨b₁, (mem_filter.mp hb₁).1⟩ ⟨b₂, (mem_filter.mp hb₂).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb₁).2, (mem_filter.mp hb₂).2⟩⟩ heq
        · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩
      rw [← hbij]
      have hsplit : Bv = (L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        ext b; simp only [Bv, L3, mem_filter, mem_union]
        constructor
        · rintro ⟨⟨hbL, hb3⟩, hvb⟩
          have hb4' := hb4 b hbL
          by_cases h4 : b.card = 4
          · exact Or.inl ⟨hbL, h4, hvb⟩
          · exact Or.inr ⟨hbL, by omega, hvb⟩
        · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩)
          · exact ⟨⟨hbL, by omega⟩, hvb⟩
          · exact ⟨⟨hbL, by omega⟩, hvb⟩
      have hd34 : Disjoint (L.filter fun b => b.card = 4 ∧ v ∈ b) (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        rw [Finset.disjoint_left]; intro b h4 h3
        have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
      rw [hsplit, card_union_of_disjoint hd34]
    have hCm_eq : Cm.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex : ∀ c ∈ Cm, ∃ e ∈ Ev, e ∈ N c := by
        intro c hc
        obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
        obtain ⟨heL, he2⟩ := mem_filter.mp (hN_sub c heN)
        exact ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨heL, he2, hve⟩, mem_biUnion.mpr ⟨c, mem_univ c, heN⟩⟩, heN⟩
      choose fe hfeEv hfeN using hex
      refine Finset.card_bij (fun c hc => fe c hc) (fun c hc => hfeEv c hc)
        (fun c₁ hc₁ c₂ hc₂ heq => ?_) (fun e he => ?_)
      · by_contra hne
        exact Finset.disjoint_left.mp (hN_pdisj c₁ c₂ hne) (hfeN c₁ hc₁) (heq ▸ hfeN c₂ hc₂)
      · obtain ⟨he2v, heU⟩ := mem_inter.mp he
        obtain ⟨c, _, heN⟩ := mem_biUnion.mp heU
        have hcCm : c ∈ Cm := mem_filter.mpr ⟨mem_univ c, e, heN, (mem_filter.mp he2v).2.2⟩
        refine ⟨c, hcCm, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hN_match c _ (hfeN c hcCm) e heN hne)
          (mem_filter.mp (mem_inter.mp (hfeEv c hcCm)).1).2.2
          (mem_filter.mp he2v).2.2
    have hfc_eq : freeC.card = (Finset.univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card := rfl
    omega
  have hno_common_free : ∀ w ∈ nbrU, ∀ c : Fin k,
      ¬ ((∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ f ∈ N c, u ∉ f) ∧
         (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ f ∈ N c, w ∉ f)) := by
    intro w hw c0 ⟨hnuB, hnuN, hnwB, hnwN⟩
    obtain ⟨he2, henu⟩ := mem_sdiff.mp (mem_filter.mp hw).2
    let N' : Fin k → Finset Block13 := fun c => if c = c0 then insert {u, w} (N c0) else N c
    have hbiU' : Finset.univ.biUnion N' = insert {u, w} (Finset.univ.biUnion N) := by
      ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨c, hc⟩
        by_cases hcc0 : c = c0
        · subst hcc0
          have hc' : f ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using hc
          rcases mem_insert.mp hc' with rfl | hf
          · exact Or.inl rfl
          · exact Or.inr ⟨c, hf⟩
        · exact Or.inr ⟨c, by simpa only [N', if_neg hcc0] using hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by simp only [N', if_pos rfl, mem_insert, true_or]⟩
        · refine ⟨c, ?_⟩
          by_cases hcc0 : c = c0
          · subst hcc0; simp only [N', if_pos rfl]; exact mem_insert_of_mem hc
          · simp only [N', if_neg hcc0]; exact hc
    have hV' :
      (∀ c, N' c ⊆ L2) ∧
      (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑L3, ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
      (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; by_cases h : c = c0
        · subst h; simp only [N', if_pos rfl]; exact insert_subset he2 (hN_sub c)
        · simp only [N', if_neg h]; exact hN_sub c
      · intro c e₁ he₁ e₂ he₂ hne
        by_cases h : c = c0
        · subst h
          have he₁' : e₁ ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using he₁
          have he₂' : e₂ ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using he₂
          rcases mem_insert.mp he₁' with rfl | h1 <;> rcases mem_insert.mp he₂' with rfl | h2
          · exact absurd rfl hne
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            rcases mem_insert.mp hz1 with rfl | hz1
            · exact hnuN e₂ h2 hz2
            · rw [mem_singleton.mp hz1] at hz2; exact hnwN e₂ h2 hz2
          · rw [Finset.disjoint_right]; intro z hz2 hz1
            rcases mem_insert.mp hz2 with rfl | hz2
            · exact hnuN e₁ h1 hz1
            · rw [mem_singleton.mp hz2] at hz1; exact hnwN e₁ h1 hz1
          · exact hN_match c e₁ h1 e₂ h2 hne
        · exact hN_match c e₁ (by simpa only [N', if_neg h] using he₁)
            e₂ (by simpa only [N', if_neg h] using he₂) hne
      · intro A f hf
        by_cases h : c3 A = c0
        · have hf' : f ∈ insert ({u, w} : Block13) (N c0) := by
            simpa only [N', h, if_pos rfl] using hf
          rcases mem_insert.mp hf' with rfl | hf1
          · rw [Finset.disjoint_right]; intro z hz hza
            rcases mem_insert.mp hz with rfl | hz
            · exact hnuB A h hza
            · rw [mem_singleton.mp hz] at hza; exact hnwB A h hza
          · exact hN_disjB A f (h.symm ▸ hf1)
        · exact hN_disjB A f (by simpa only [N', if_neg h] using hf)
      · intro c₁ c₂ hne
        by_cases h1 : c₁ = c0 <;> by_cases h2 : c₂ = c0
        · exfalso; exact hne (h1.trans h2.symm)
        · subst h1; simp only [N', if_pos rfl, if_neg h2, Finset.disjoint_insert_left]
          exact ⟨fun hm => henu (mem_biUnion.mpr ⟨c₂, mem_univ _, hm⟩), hN_pdisj c₁ c₂ hne⟩
        · subst h2; simp only [N', if_neg h1, if_pos rfl, Finset.disjoint_insert_right]
          exact ⟨fun hm => henu (mem_biUnion.mpr ⟨c₁, mem_univ _, hm⟩), hN_pdisj c₁ c₂ hne⟩
        · simp only [N', if_neg h1, if_neg h2]; exact hN_pdisj c₁ c₂ hne
      · intro v hvP
        exact (card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (by rw [hbiU']; exact subset_insert _ _))).trans (hN_P v hvP)
    have hPhi_le : (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card - (13 - k))) ≤
        ∑ v : Fin 13, (rem v - (13 - k)) := by
      refine sum_le_sum fun v _ => ?_
      have h1 : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤ rem v :=
        card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (by rw [hbiU']; exact subset_insert _ _))
      omega
    have hcard' : (Finset.univ.biUnion N').card = (Finset.univ.biUnion N).card + 1 := by
      rw [hbiU', card_insert_of_notMem henu]
    have hbiU_lt : (Finset.univ.biUnion N).card < 78 := by
      have hsub : insert {u, w} (Finset.univ.biUnion N) ⊆ L2 :=
        insert_subset he2 (fun f hf => by obtain ⟨c, _, hc⟩ := mem_biUnion.mp hf; exact hN_sub c hc)
      have := card_le_card hsub; rw [card_insert_of_notMem henu] at this; omega
    have hmin' := hNmin N' hV'
    change 100 * (∑ v : Fin 13, (rem v - (13 - k))) + (78 - (Finset.univ.biUnion N).card) ≤ _ at hmin'
    omega
  have hmax_ineq : ∀ w ∈ nbrU, rem u + rem w + (2 * d4 u + d3 u) + (2 * d4 w + d3 w) ≤ 24 - k := by
    intro w hw
    let freeU := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ f ∈ N c, u ∉ f)
    let freeW := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ f ∈ N c, w ∉ f)
    have hdisj : Disjoint freeU freeW := by
      rw [Finset.disjoint_left]
      intro c hcu hcw
      obtain ⟨h1, h2⟩ := (mem_filter.mp hcu).2
      obtain ⟨h3, h4⟩ := (mem_filter.mp hcw).2
      exact hno_common_free w hw c ⟨h1, h2, h3, h4⟩
    have hsum_le : freeU.card + freeW.card ≤ k := by
      rw [← card_union_of_disjoint hdisj]
      calc (freeU ∪ freeW).card ≤ (Finset.univ : Finset (Fin k)).card := card_le_card (subset_univ _)
        _ = k := by simp
    have hfu : freeU.card + d4 u + d3 u +
        ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card = k := hfree_card u
    have hfw : freeW.card + d4 w + d3 w +
        ((L.filter fun b => b.card = 2 ∧ w ∈ b) ∩ Finset.univ.biUnion N).card = k := hfree_card w
    have h12u := deg_eq_12_gen L hsize hlin hcov hb4 u
    have h12w := deg_eq_12_gen L hsize hlin hcov hb4 w
    have hru : rem u + ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card =
        (L.filter fun b => b.card = 2 ∧ u ∈ b).card := card_sdiff_add_card_inter _ _
    have hrw : rem w + ((L.filter fun b => b.card = 2 ∧ w ∈ b) ∩ Finset.univ.biUnion N).card =
        (L.filter fun b => b.card = 2 ∧ w ∈ b).card := card_sdiff_add_card_inter _ _
    change _ + 3 * d4 u + 2 * d3 u = 12 at h12u
    change _ + 3 * d4 w + 2 * d3 w = 12 at h12w
    omega
  have hswap_ineq : ∀ w ∈ nbrU, (rem u + k - 12 + (2 * d4 u + d3 u)) - (d4 w + d3 w) ≤ (BAD.erase w).card := by
    intro w hw
    obtain ⟨he2, henu⟩ := mem_sdiff.mp (mem_filter.mp hw).2
    have huw : u ≠ w := by
      intro rfl
      have h2 := (mem_filter.mp he2).2
      rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
    let freeU := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ f ∈ N c, u ∉ f)
    let Cw := freeU.filter fun c : Fin k => ∀ A : ↑L3, c3 A = c → w ∉ A.1
    have hfreeU_val : freeU.card = rem u + k - 12 + (2 * d4 u + d3 u) := by
      have hfu : freeU.card + d4 u + d3 u +
          ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card = k := hfree_card u
      have h12u := deg_eq_12_gen L hsize hlin hcov hb4 u
      change _ + 3 * d4 u + 2 * d3 u = 12 at h12u
      have hru : rem u + ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card =
          (L.filter fun b => b.card = 2 ∧ u ∈ b).card := card_sdiff_add_card_inter _ _
      have hu_over' : 14 - k ≤ rem u := hu_over
      omega
    have hCw_ge : freeU.card - (d4 w + d3 w) ≤ Cw.card := by
      let Cbad := freeU.filter fun c : Fin k => ∃ A : ↑L3, c3 A = c ∧ w ∈ A.1
      have hsplit : Cw.card + Cbad.card = freeU.card := by
        have h1 := card_filter_add_card_filter_not (s := freeU) (fun c : Fin k => ∀ A : ↑L3, c3 A = c → w ∉ A.1)
        have h2 : freeU.filter (fun c : Fin k => ¬ ∀ A : ↑L3, c3 A = c → w ∉ A.1) = Cbad := by
          ext c; simp only [Cbad, mem_filter, not_forall, Classical.not_not]
          exact ⟨fun ⟨hc, A, hA, hw⟩ => ⟨hc, A, hA, hw⟩, fun ⟨hc, A, hA, hw⟩ => ⟨hc, A, hA, hw⟩⟩
        rw [← h2]; exact h1
      have hCbad_le : Cbad.card ≤ d4 w + d3 w := by
        let Bw := L3.filter fun b => w ∈ b
        have hBw_eq : Bw.card = d4 w + d3 w := by
          have hsp : Bw = (L.filter fun b => b.card = 4 ∧ w ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ w ∈ b) := by
            ext b; simp only [Bw, L3, mem_filter, mem_union]
            constructor
            · rintro ⟨⟨hbL, hb3⟩, hwb⟩
              have hb4' := hb4 b hbL
              by_cases h4 : b.card = 4
              · exact Or.inl ⟨hbL, h4, hwb⟩
              · exact Or.inr ⟨hbL, by omega, hwb⟩
            · rintro (⟨hbL, h4, hwb⟩ | ⟨hbL, h3, hwb⟩)
              · exact ⟨⟨hbL, by omega⟩, hwb⟩
              · exact ⟨⟨hbL, by omega⟩, hwb⟩
          have hd34 : Disjoint (L.filter fun b => b.card = 4 ∧ w ∈ b) (L.filter fun b => b.card = 3 ∧ w ∈ b) := by
            rw [Finset.disjoint_left]; intro b h4 h3
            have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
          rw [hsp, card_union_of_disjoint hd34]
        rw [← hBw_eq]
        have hex : ∀ c ∈ Cbad, ∃ b ∈ Bw, ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c := by
          intro c hc
          obtain ⟨A, hA, hwA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hwA⟩, A.2, hA⟩
        choose fb hfbBw hfb3 hfbC using hex
        have hinj : Set.InjOn (fun c => if h : c ∈ Cbad then fb c h else ∅) (Cbad : Set (Fin k)) := by
          intro c₁ hc₁ c₂ hc₂ heq
          simp only [mem_coe] at hc₁ hc₂
          simp only [dif_pos hc₁, dif_pos hc₂] at heq
          rw [← hfbC c₁ hc₁, ← hfbC c₂ hc₂]
          congr 1; exact Subtype.ext heq
        exact Finset.card_le_card_of_injOn _ (fun c hc => by
          change (if h : c ∈ Cbad then fb c h else ∅) ∈ Bw
          rw [dif_pos (mem_coe.mp hc)]; exact hfbBw c (mem_coe.mp hc)) hinj
      omega
    have hex_z : ∀ c ∈ Cw, ∃ z ∈ BAD.erase w, ({w, z} : Block13) ∈ N c := by
      intro c hc
      obtain ⟨hcu, hnwB⟩ := mem_filter.mp hc
      obtain ⟨hnuB, hnuN⟩ := (mem_filter.mp hcu).2
      have hex_e : ∃ e ∈ N c, w ∈ e := by
        by_contra hno
        exact hno_common_free w hw c ⟨hnuB, hnuN, hnwB, fun f hf hwf => hno ⟨f, hf, hwf⟩⟩
      obtain ⟨e, heN, hwe⟩ := hex_e
      have he2c : e.card = 2 := (mem_filter.mp (hN_sub c heN)).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2c
      have hex_pair : ∃ z : Fin 13, z ≠ w ∧ ({w, z} : Block13) ∈ N c := by
        rcases mem_insert.mp hwe with rfl | hwb
        · exact ⟨b, hab.symm, heN⟩
        · have hwb' : w = b := mem_singleton.mp hwb
          subst hwb'
          exact ⟨a, hab, by rwa [Finset.pair_comm]⟩
      obtain ⟨z, hzw, hwzN⟩ := hex_pair
      have hzu : z ≠ u := fun h => hnuN {w, z} hwzN (h ▸ mem_insert_of_mem (mem_singleton_self z))
      refine ⟨z, mem_erase.mpr ⟨hzw, mem_erase.mpr ⟨hzu, ?_⟩⟩, hwzN⟩
      by_contra hnot
      rw [mem_union, mem_filter] at hnot
      have hzP : z ∉ P := fun h => hnot (Or.inl h)
      have hz_rem : rem z < 13 - k := by
        by_contra hge
        exact hnot (Or.inr ⟨mem_univ z, by omega⟩)
      let N' : Fin k → Finset Block13 := fun c' =>
        if c' = c then insert {u, w} ((N c).erase {w, z}) else N c'
      have hne_edges : ({u, w} : Block13) ≠ {w, z} := fun h =>
        henu (mem_biUnion.mpr ⟨c, mem_univ c, h ▸ hwzN⟩)
      have hbiU' : Finset.univ.biUnion N' = insert {u, w} ((Finset.univ.biUnion N).erase {w, z}) := by
        ext f
        simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_erase]
        constructor
        · rintro ⟨c', hc'⟩
          by_cases hcc' : c' = c
          · subst hcc'
            have hc'' : f ∈ insert ({u, w} : Block13) ((N c').erase {w, z}) := by
              simpa only [N', if_pos rfl] using hc'
            rcases mem_insert.mp hc'' with rfl | hf1
            · exact Or.inl rfl
            · obtain ⟨hnef, hfN⟩ := mem_erase.mp hf1
              exact Or.inr ⟨hnef, c', hfN⟩
          · have hc'' : f ∈ N c' := by simpa only [N', if_neg hcc'] using hc'
            have hnef : f ≠ {w, z} := fun h =>
              Finset.disjoint_left.mp (hN_pdisj c' c hcc') hc'' (h ▸ hwzN)
            exact Or.inr ⟨hnef, c', hc''⟩
        · rintro (rfl | ⟨hnef, c', hc'⟩)
          · exact ⟨c, by simp only [N', if_pos rfl, mem_insert, true_or]⟩
          · refine ⟨c', ?_⟩
            by_cases hcc' : c' = c
            · subst hcc'; simp only [N', if_pos rfl]
              exact mem_insert_of_mem (mem_erase.mpr ⟨hnef, hc'⟩)
            · simp only [N', if_neg hcc']; exact hc'
      have hV' :
        (∀ c', N' c' ⊆ L2) ∧
        (∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A : ↑L3, ∀ f ∈ N' (c3 A), Disjoint A.1 f) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
        (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro c'
          by_cases hcc' : c' = c
          · subst hcc'; simp only [N', if_pos rfl]
            exact insert_subset he2 ((erase_subset _ _).trans (hN_sub c'))
          · simp only [N', if_neg hcc']; exact hN_sub c'
        · intro c' e₁ he₁ e₂ he₂ hne
          by_cases hcc' : c' = c
          · subst hcc'
            have he₁' : e₁ ∈ insert ({u, w} : Block13) ((N c').erase {w, z}) := by
              simpa only [N', if_pos rfl] using he₁
            have he₂' : e₂ ∈ insert ({u, w} : Block13) ((N c').erase {w, z}) := by
              simpa only [N', if_pos rfl] using he₂
            rcases mem_insert.mp he₁' with rfl | h1' <;> rcases mem_insert.mp he₂' with rfl | h2'
            · exact absurd rfl hne
            · obtain ⟨hne2, h2⟩ := mem_erase.mp h2'
              rw [Finset.disjoint_left]; intro y hy1 hy2
              rcases mem_insert.mp hy1 with rfl | hy1
              · exact hnuN e₂ h2 hy2
              · rw [mem_singleton.mp hy1] at hy2
                exact Finset.disjoint_left.mp (hN_match c' e₂ h2 {w, z} hwzN hne2) hy2 (mem_insert_self w {z})
            · obtain ⟨hne1, h1⟩ := mem_erase.mp h1'
              rw [Finset.disjoint_right]; intro y hy2 hy1
              rcases mem_insert.mp hy2 with rfl | hy2
              · exact hnuN e₁ h1 hy1
              · rw [mem_singleton.mp hy2] at hy1
                exact Finset.disjoint_left.mp (hN_match c' e₁ h1 {w, z} hwzN hne1) hy1 (mem_insert_self w {z})
            · exact hN_match c' e₁ (mem_erase.mp h1').2 e₂ (mem_erase.mp h2').2 hne
          · exact hN_match c' e₁ (by simpa only [N', if_neg hcc'] using he₁)
              e₂ (by simpa only [N', if_neg hcc'] using he₂) hne
        · intro A f hf
          by_cases hcc' : c3 A = c
          · have hf' : f ∈ insert ({u, w} : Block13) ((N c).erase {w, z}) := by
              simpa only [N', hcc', if_pos rfl] using hf
            rcases mem_insert.mp hf' with rfl | hf1
            · rw [Finset.disjoint_right]; intro y hy hya
              rcases mem_insert.mp hy with rfl | hy
              · exact hnuB A hcc' hya
              · rw [mem_singleton.mp hy] at hya; exact hnwB A hcc' hya
            · exact hN_disjB A f (hcc'.symm ▸ (mem_erase.mp hf1).2)
          · exact hN_disjB A f (by simpa only [N', if_neg hcc'] using hf)
        · intro c₁ c₂ hne
          by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c
          · exfalso; exact hne (h1.trans h2.symm)
          · subst h1; simp only [N', if_pos rfl, if_neg h2, Finset.disjoint_insert_left]
            exact ⟨fun hm => henu (mem_biUnion.mpr ⟨c₂, mem_univ _, hm⟩),
              (hN_pdisj c₁ c₂ hne).mono_left (erase_subset _ _)⟩
          · subst h2; simp only [N', if_neg h1, if_pos rfl, Finset.disjoint_insert_right]
            exact ⟨fun hm => henu (mem_biUnion.mpr ⟨c₁, mem_univ _, hm⟩),
              (hN_pdisj c₁ c₂ hne).mono_right (erase_subset _ _)⟩
          · simp only [N', if_neg h1, if_neg h2]; exact hN_pdisj c₁ c₂ hne
        · intro v hvP
          have hvz : v ≠ z := fun h => hzP (h ▸ hvP)
          have hrem_le' : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤ rem v := by
            by_cases hvw : v = w
            · subst hvw
              let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
              have h1 : (Ev \ Finset.univ.biUnion N') = insert {v, z} ((Ev \ Finset.univ.biUnion N).erase {u, v}) := by
                ext f; rw [hbiU']
                simp only [Ev, mem_sdiff, mem_insert, mem_erase, mem_filter]
                by_cases hfuw : f = {u, v}
                · subst hfuw; simp [hne_edges]
                · by_cases hfwz : f = {v, z}
                  · subst hfwz
                    have hL2wz := mem_filter.mp (hN_sub c hwzN)
                    have hinU : ({v, z} : Block13) ∈ Finset.univ.biUnion N := mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩
                    simp [hL2wz.1, hL2wz.2, hne_edges.symm, hinU]
                  · simp [hfuw, hfwz]
              have huw_in : ({u, v} : Block13) ∈ Ev \ Finset.univ.biUnion N :=
                mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he2).1, (mem_filter.mp he2).2,
                  mem_insert_of_mem (mem_singleton_self v)⟩, henu⟩
              have hwz_not : ({v, z} : Block13) ∉ (Ev \ Finset.univ.biUnion N).erase {u, v} := fun h =>
                (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩)
              change (Ev \ Finset.univ.biUnion N').card ≤ (Ev \ Finset.univ.biUnion N).card
              rw [h1, card_insert_of_notMem hwz_not, card_erase_of_mem huw_in]
              have hpos : 0 < (Ev \ Finset.univ.biUnion N).card := Finset.card_pos.mpr ⟨{u, v}, huw_in⟩
              omega
            · refine card_le_card fun f hf => ?_
              obtain ⟨hfEv, hfnU'⟩ := mem_sdiff.mp hf
              refine mem_sdiff.mpr ⟨hfEv, fun hfU => hfnU' ?_⟩
              rw [hbiU']; refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hfU⟩)
              intro rfl
              rcases mem_insert.mp (mem_filter.mp hfEv).2.2 with h | h
              · exact hvw h
              · exact hvz (mem_singleton.mp h)
          exact hrem_le'.trans (hN_P v hvP)
      have hcard_biU' : (Finset.univ.biUnion N').card = (Finset.univ.biUnion N).card := by
        rw [hbiU', card_insert_of_notMem (fun h => henu (mem_erase.mp h).2),
            card_erase_of_mem (mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩)]
        have hpos : 0 < (Finset.univ.biUnion N).card :=
          Finset.card_pos.mpr ⟨{w, z}, mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩⟩
        omega
      let rem' := fun v : Fin 13 => ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card
      have hrem'_u : rem' u = rem u - 1 := by
        let Eu := L.filter fun e => e.card = 2 ∧ u ∈ e
        have heq : Eu \ Finset.univ.biUnion N' = (Eu \ Finset.univ.biUnion N).erase {u, w} := by
          ext f; rw [hbiU']
          simp only [Eu, mem_sdiff, mem_insert, mem_erase, mem_filter]
          by_cases hfuw : f = {u, w}
          · subst hfuw; simp
          · by_cases hfwz : f = {w, z}
            · subst hfwz
              have hun : u ∉ ({w, z} : Block13) := fun h => by
                rcases mem_insert.mp h with h1 | h2
                · exact huw h1
                · exact hzu (mem_singleton.mp h2).symm
              simp [hfuw, hun]
            · simp [hfuw, hfwz]
        have huw_in : ({u, w} : Block13) ∈ Eu \ Finset.univ.biUnion N :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he2).1, (mem_filter.mp he2).2,
            mem_insert_self u {w}⟩, henu⟩
        change (Eu \ Finset.univ.biUnion N').card = _
        rw [heq, card_erase_of_mem huw_in]
      have hrem'_z : rem' z ≤ rem z + 1 := by
        let Ez := L.filter fun e => e.card = 2 ∧ z ∈ e
        have hsub : Ez \ Finset.univ.biUnion N' ⊆ insert {w, z} (Ez \ Finset.univ.biUnion N) := by
          intro f hf
          obtain ⟨hfEz, hfnU'⟩ := mem_sdiff.mp hf
          by_cases hfwz : f = {w, z}
          · exact hfwz ▸ mem_insert_self _ _
          · refine mem_insert_of_mem (mem_sdiff.mpr ⟨hfEz, fun hfU => hfnU' ?_⟩)
            rw [hbiU']; exact mem_insert_of_mem (mem_erase.mpr ⟨hfwz, hfU⟩)
        exact (card_le_card hsub).trans (card_insert_le _ _)
      have hrem'_other : ∀ v : Fin 13, v ≠ u → v ≠ z → rem' v ≤ rem v := by
        intro v hvu hvz
        by_cases hvw : v = w
        · subst hvw
          let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
          have h1 : (Ev \ Finset.univ.biUnion N') = insert {v, z} ((Ev \ Finset.univ.biUnion N).erase {u, v}) := by
            ext f; rw [hbiU']
            simp only [Ev, mem_sdiff, mem_insert, mem_erase, mem_filter]
            by_cases hfuw : f = {u, v}
            · subst hfuw; simp [hne_edges]
            · by_cases hfwz : f = {v, z}
              · subst hfwz
                have hL2wz := mem_filter.mp (hN_sub c hwzN)
                have hinU : ({v, z} : Block13) ∈ Finset.univ.biUnion N := mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩
                simp [hL2wz.1, hL2wz.2, hne_edges.symm, hinU]
              · simp [hfuw, hfwz]
          have huw_in : ({u, v} : Block13) ∈ Ev \ Finset.univ.biUnion N :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he2).1, (mem_filter.mp he2).2,
              mem_insert_of_mem (mem_singleton_self v)⟩, henu⟩
          have hwz_not : ({v, z} : Block13) ∉ (Ev \ Finset.univ.biUnion N).erase {u, v} := fun h =>
            (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩)
          change (Ev \ Finset.univ.biUnion N').card ≤ (Ev \ Finset.univ.biUnion N).card
          rw [h1, card_insert_of_notMem hwz_not, card_erase_of_mem huw_in]
          have hpos : 0 < (Ev \ Finset.univ.biUnion N).card := Finset.card_pos.mpr ⟨{u, v}, huw_in⟩
          omega
        · refine card_le_card fun f hf => ?_
          obtain ⟨hfEv, hfnU'⟩ := mem_sdiff.mp hf
          refine mem_sdiff.mpr ⟨hfEv, fun hfU => hfnU' ?_⟩
          rw [hbiU']; refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hfU⟩)
          intro rfl
          rcases mem_insert.mp (mem_filter.mp hfEv).2.2 with h | h
          · exact hvw h
          · exact hvz (mem_singleton.mp h)
      have hu_over' : 14 - k ≤ rem u := hu_over
      have hPhi_lt : (∑ v : Fin 13, (rem' v - (13 - k))) < ∑ v : Fin 13, (rem v - (13 - k)) := by
        refine Finset.sum_lt_sum (fun v _ => ?_) ⟨u, mem_univ u, ?_⟩
        · by_cases hvu : v = u
          · subst hvu; omega
          · by_cases hvz : v = z
            · subst hvz; omega
            · have := hrem'_other v hvu hvz; omega
        · omega
      have hmin' := hNmin N' hV'
      change 100 * (∑ v : Fin 13, (rem v - (13 - k))) + (78 - (Finset.univ.biUnion N).card) ≤
        100 * (∑ v : Fin 13, (rem' v - (13 - k))) + (78 - (Finset.univ.biUnion N').card) at hmin'
      omega
    choose fz hfzB hfzN using hex_z
    have hinj : Set.InjOn (fun c => if h : c ∈ Cw then fz c h else w) (Cw : Set (Fin k)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      simp only [mem_coe] at hc₁ hc₂
      simp only [dif_pos hc₁, dif_pos hc₂] at heq
      by_contra hne
      have h1 : ({w, fz c₁ hc₁} : Block13) ∈ N c₁ := hfzN c₁ hc₁
      have h2 : ({w, fz c₁ hc₁} : Block13) ∈ N c₂ := by
        have : ({w, fz c₁ hc₁} : Block13) = {w, fz c₂ hc₂} := by rw [heq]
        rw [this]; exact hfzN c₂ hc₂
      exact Finset.disjoint_left.mp (hN_pdisj c₁ c₂ hne) h1 h2
    have hCw_le : Cw.card ≤ (BAD.erase w).card :=
      Finset.card_le_card_of_injOn _ (fun c hc => by
        change (if h : c ∈ Cw then fz c h else w) ∈ BAD.erase w
        rw [dif_pos (mem_coe.mp hc)]; exact hfzB c (mem_coe.mp hc)) hinj
    omega
  exact ⟨hnbrU_card, hmax_ineq, hswap_ineq⟩



/- ## Wrappers: `precover_from_parts`, `no_over_n4_eq_8`, `no_over_n4_eq_7_clique` -/

private def permMiddleSlice {k f d : ℕ} (hfd : f + d ≤ k) (perm_mid : Fin d ≃ Fin d) : Fin k ≃ Fin k :=
  let toFun : Fin k → Fin k := fun t =>
    if h1 : f ≤ t.1 ∧ t.1 < f + d then
      ⟨f + (perm_mid ⟨t.1 - f, by omega⟩).1, by have := (perm_mid ⟨t.1 - f, by omega⟩).2; omega⟩
    else t
  let invFun : Fin k → Fin k := fun t =>
    if h1 : f ≤ t.1 ∧ t.1 < f + d then
      ⟨f + (perm_mid.symm ⟨t.1 - f, by omega⟩).1, by have := (perm_mid.symm ⟨t.1 - f, by omega⟩).2; omega⟩
    else t
  { toFun := toFun
    invFun := invFun
    left_inv := fun t => by
      dsimp only [toFun, invFun]
      by_cases h1 : f ≤ t.1 ∧ t.1 < f + d
      · rw [dif_pos h1]
        set p := perm_mid ⟨t.1 - f, by omega⟩
        have hp2 : p.1 < d := p.2
        have h2 : f ≤ f + p.1 ∧ f + p.1 < f + d := ⟨Nat.le_add_right f p.1, by omega⟩
        rw [dif_pos h2]
        apply Fin.ext
        have heq : (⟨f + p.1 - f, by omega⟩ : Fin d) = p := Fin.ext (Nat.add_sub_cancel_left f p.1)
        have hval : (perm_mid.symm ⟨f + p.1 - f, by omega⟩).1 = t.1 - f := by
          rw [heq]; simp only [p, Equiv.symm_apply_apply]
        dsimp only; rw [hval]; omega
      · rw [dif_neg h1, dif_neg h1]
    right_inv := fun t => by
      dsimp only [toFun, invFun]
      by_cases h1 : f ≤ t.1 ∧ t.1 < f + d
      · rw [dif_pos h1]
        set p := perm_mid.symm ⟨t.1 - f, by omega⟩
        have hp2 : p.1 < d := p.2
        have h2 : f ≤ f + p.1 ∧ f + p.1 < f + d := ⟨Nat.le_add_right f p.1, by omega⟩
        rw [dif_pos h2]
        apply Fin.ext
        have heq : (⟨f + p.1 - f, by omega⟩ : Fin d) = p := Fin.ext (Nat.add_sub_cancel_left f p.1)
        have hval : (perm_mid ⟨f + p.1 - f, by omega⟩).1 = t.1 - f := by
          rw [heq]; simp only [p, Equiv.apply_symm_apply]
        dsimp only; rw [hval]; omega
      · rw [dif_neg h1, dif_neg h1] }

private abbrev embFirst {k f d l : ℕ} (hfdl : f + d + l ≤ k) (t : Fin f) : Fin k :=
  ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.le_trans (Nat.le_add_right f d) (Nat.le_trans (Nat.le_add_right _ l) hfdl))⟩

private abbrev embMid {k f d l : ℕ} (hfdl : f + d + l ≤ k) (j : Fin d) : Fin k :=
  ⟨f + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 f) (Nat.le_trans (Nat.le_add_right _ l) hfdl)⟩

private abbrev embLast {k f d l : ℕ} (hfdl : f + d + l ≤ k) (t : Fin l) : Fin k :=
  ⟨f + d + t.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 (f + d)) hfdl⟩

set_option maxHeartbeats 1200000 in
lemma precover_from_parts (L : Finset Block13)
    {k m f d l : ℕ} (hd : 0 < d) (hfdl : f + d + l ≤ k)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (ord0 : Fin k ≃ Fin k)
    (xs : Fin m → Fin 13) (hxs_inj : Function.Injective xs)
    (A_first : Fin f → Finset (Fin m))
    (A_last : Fin l → Finset (Fin m))
    (need_mid : Fin m → ℕ)
    (forbid_mid : Fin m → Finset (Fin d))
    (hfeas : ∀ i : Fin m, need_mid i + (forbid_mid i).card ≤ d)
    (hforb_first : ∀ t : Fin f, ∀ i ∈ A_first t, ∀ b,
      c3 b = ord0 (embFirst hfdl t) → xs i ∉ b.1)
    (hforb_mid : ∀ j : Fin d, ∀ i : Fin m, j ∉ forbid_mid i → ∀ b,
      c3 b = ord0 (embMid hfdl j) → xs i ∉ b.1)
    (hforb_last : ∀ t : Fin l, ∀ i ∈ A_last t, ∀ b,
      c3 b = ord0 (embLast hfdl t) → xs i ∉ b.1)
    (hcap_first : ∀ t : Fin f, ∀ i ∈ A_first t,
      (A_first t).card + t.1 ≤
      ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
        ∀ b, c3 b = ord0 (embFirst hfdl t) → Disjoint e b.1).card)
    (hcap_last : ∀ t : Fin l, ∀ i ∈ A_last t,
      (A_last t).card +
        ((Finset.univ.filter fun u : Fin f => i ∈ A_first u).card +
          need_mid i + (Finset.univ.filter fun u : Fin l => i ∈ A_last u).card - 1) ≤
      ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
        ∀ b, c3 b = ord0 (embLast hfdl t) → Disjoint e b.1).card)
    (io_mid : Fin m → ℕ)
    (hio_mid : ∀ j : Fin d, ∀ i : Fin m, j ∉ forbid_mid i →
      io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
        ∀ b, c3 b = ord0 (embMid hfdl j) → Disjoint e b.1).card)
    (f_avoid : Fin m → Finset (Fin f))
    (hf_avoid : ∀ i : Fin m, ∀ u : Fin f,
      (∀ b, c3 b = ord0 (embFirst hfdl u) → xs i ∉ b.1) →
      u ∈ f_avoid i)
    (hbal_ok : ∀ M q r s D : ℕ,
      M ≤ m → 1 ≤ q → q + r + s = d →
      d * M = (∑ i : Fin m, need_mid i) + r + D →
      2 * s ≤ D → D ≤ ∑ i : Fin m, (forbid_mid i).card → D ≤ s * M → (s = 0 → D = 0) →
      ∀ i : Fin m, 0 < need_mid i →
        M + min ((f_avoid i).card + (q - 1))
          ((Finset.univ.filter fun u : Fin f => i ∈ A_first u).card +
            need_mid i + (Finset.univ.filter fun u : Fin l => i ∈ A_last u).card - 1) ≤ io_mid i ∧
        (0 < r + s →
          (M - 1) + ((Finset.univ.filter fun u : Fin f => i ∈ A_first u).card +
            need_mid i + (Finset.univ.filter fun u : Fin l => i ∈ A_last u).card - 1) ≤ io_mid i)) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ b, ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ i : Fin m,
        (Finset.univ.filter fun u : Fin f => i ∈ A_first u).card +
        need_mid i +
        (Finset.univ.filter fun u : Fin l => i ∈ A_last u).card ≤
        ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  obtain ⟨S, perm_mid, hSc, hSd, hbal, hord_mid⟩ :=
    exists_balanced_ordered_schedule forbid_mid need_mid hfeas
  have hparams := balanced_schedule_params hd forbid_mid need_mid S perm_mid hSc hbal hord_mid
  dsimp only at hparams
  obtain ⟨hMm, hq1, hqrs, hdM, h2s, hDF, hDsM, hs0, hleM, hge_q⟩ := hparams
  let load := fun c : Fin d => (Finset.univ.filter fun i : Fin m => c ∈ S i).card
  let M := load (perm_mid ⟨0, hd⟩)
  let q := (Finset.univ.filter fun j : Fin d => load (perm_mid j) = M).card
  let r := (Finset.univ.filter fun j : Fin d => load (perm_mid j) + 1 = M).card
  let s := (Finset.univ.filter fun j : Fin d => load (perm_mid j) + 2 ≤ M).card
  let D := ∑ j ∈ Finset.univ.filter (fun j : Fin d => load (perm_mid j) + 2 ≤ M), (M - load (perm_mid j))
  let ord : Fin k ≃ Fin k := (permMiddleSlice (show f + d ≤ k by omega) perm_mid).trans ord0
  let need_tot_i : Fin m → ℕ := fun i =>
    (Finset.univ.filter fun u : Fin f => i ∈ A_first u).card +
    need_mid i + (Finset.univ.filter fun u : Fin l => i ∈ A_last u).card
  let need : Fin 13 → ℕ := fun v =>
    if h : ∃ i : Fin m, xs i = v then need_tot_i h.choose else 0
  let A_idx : Fin k → Finset (Fin m) := fun t =>
    if h1 : t.1 < f then A_first ⟨t.1, h1⟩
    else if h2 : t.1 < f + d then Finset.univ.filter fun i : Fin m => perm_mid ⟨t.1 - f, by omega⟩ ∈ S i
    else if h3 : t.1 < f + d + l then A_last ⟨t.1 - (f + d), by omega⟩
    else ∅
  let A : Fin k → Finset (Fin 13) := fun t => (A_idx t).image xs
  have hA_card : ∀ t : Fin k, (A t).card = (A_idx t).card := fun t =>
    Finset.card_image_of_injective _ hxs_inj
  have hord_lt_f : ∀ t : Fin k, (ht : t.1 < f) → ord t = ord0 (embFirst hfdl ⟨t.1, ht⟩) := fun t ht => by
    simp only [ord, Equiv.trans_apply, permMiddleSlice, Equiv.coe_fn_mk, embFirst]
    rw [dif_neg (by omega)]
  have hord_mid_eq : ∀ t : Fin k, (h1 : f ≤ t.1) → (h2 : t.1 < f + d) →
      ord t = ord0 (embMid hfdl (perm_mid ⟨t.1 - f, by omega⟩)) := by
    intro t h1 h2
    simp only [ord, Equiv.trans_apply, permMiddleSlice, Equiv.coe_fn_mk, embMid]
    rw [dif_pos ⟨h1, h2⟩]
  have hord_last_eq : ∀ t : Fin k, (h1 : f + d ≤ t.1) → (h2 : t.1 < f + d + l) →
      ord t = ord0 (embLast hfdl ⟨t.1 - (f + d), by omega⟩) := by
    intro t h1 h2
    simp only [ord, Equiv.trans_apply, permMiddleSlice, Equiv.coe_fn_mk, embLast]
    rw [dif_neg (by omega)]
    exact congrArg ord0 (Fin.ext (by dsimp only; omega))
  have hneed_xs : ∀ i : Fin m, need (xs i) = need_tot_i i := by
    intro i
    have hex : ∃ j : Fin m, xs j = xs i := ⟨i, rfl⟩
    simp only [need, dif_pos hex]
    congr 1; exact hxs_inj hex.choose_spec
  have hforb' : ∀ t : Fin k, ∀ v ∈ A t, ∀ b, c3 b = ord t → v ∉ b.1 := by
    intro t v hv b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    by_cases h1 : t.1 < f
    · simp only [A_idx, dif_pos h1] at hi
      rw [hord_lt_f t h1] at hb
      exact hforb_first ⟨t.1, h1⟩ i hi b hb
    · by_cases h2 : t.1 < f + d
      · simp only [A_idx, dif_neg h1, dif_pos h2] at hi
        have hmemS : perm_mid ⟨t.1 - f, by omega⟩ ∈ S i := (mem_filter.mp hi).2
        have hnf : perm_mid ⟨t.1 - f, by omega⟩ ∉ forbid_mid i :=
          Finset.disjoint_left.mp (hSd i) hmemS
        rw [hord_mid_eq t (by omega) h2] at hb
        exact hforb_mid (perm_mid ⟨t.1 - f, by omega⟩) i hnf b hb
      · by_cases h3 : t.1 < f + d + l
        · simp only [A_idx, dif_neg h1, dif_neg h2, dif_pos h3] at hi
          rw [hord_last_eq t (by omega) h3] at hb
          exact hforb_last ⟨t.1 - (f + d), by omega⟩ i hi b hb
        · simp only [A_idx, dif_neg h1, dif_neg h2, dif_neg h3] at hi
          exact absurd hi (notMem_empty i)
  have hneed' : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin k => v ∈ A t).card := by
    intro v
    by_cases hex : ∃ i : Fin m, xs i = v
    · obtain ⟨i, rfl⟩ := hex
      rw [hneed_xs i]
      let eT1 : Fin f ↪ Fin k := ⟨fun u : Fin f => ⟨u.1, Nat.lt_of_lt_of_le u.2 (Nat.le_trans (Nat.le_add_right f d) (Nat.le_trans (Nat.le_add_right _ l) hfdl))⟩,
        fun a b h => Fin.ext (by have := congrArg (fun z : Fin k => z.1) h; dsimp only at this; exact this)⟩
      let eT2 : Fin d ↪ Fin k := ⟨fun c : Fin d => ⟨f + (perm_mid.symm c).1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (perm_mid.symm c).2 f) (Nat.le_trans (Nat.le_add_right _ l) hfdl)⟩,
        fun a b h => perm_mid.symm.injective (Fin.ext (by have := congrArg (fun z : Fin k => z.1) h; dsimp only at this; omega))⟩
      let eT3 : Fin l ↪ Fin k := ⟨fun u : Fin l => ⟨f + d + u.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left u.2 (f + d)) hfdl⟩,
        fun a b h => Fin.ext (by have := congrArg (fun z : Fin k => z.1) h; dsimp only at this; omega)⟩
      have heT1_val : ∀ u : Fin f, (eT1 u).1 = u.1 := fun _ => rfl
      have heT2_val : ∀ c : Fin d, (eT2 c).1 = f + (perm_mid.symm c).1 := fun _ => rfl
      have heT3_val : ∀ u : Fin l, (eT3 u).1 = f + d + u.1 := fun _ => rfl
      let T1 := (Finset.univ.filter fun u : Fin f => i ∈ A_first u).map eT1
      let T2 := (S i).map eT2
      let T3 := (Finset.univ.filter fun u : Fin l => i ∈ A_last u).map eT3
      have hd12 : Disjoint T1 T2 := by
        rw [Finset.disjoint_left]; intro t h1 h2
        obtain ⟨u, _, rfl⟩ := mem_map.mp h1; obtain ⟨c, _, hc⟩ := mem_map.mp h2
        have hu := u.2; have := congrArg (fun z : Fin k => z.1) hc
        rw [heT1_val, heT2_val] at this; omega
      have hd13 : Disjoint T1 T3 := by
        rw [Finset.disjoint_left]; intro t h1 h3
        obtain ⟨u, _, rfl⟩ := mem_map.mp h1; obtain ⟨u', _, hu'⟩ := mem_map.mp h3
        have hu := u.2; have := congrArg (fun z : Fin k => z.1) hu'
        rw [heT1_val, heT3_val] at this; omega
      have hd23 : Disjoint T2 T3 := by
        rw [Finset.disjoint_left]; intro t h2 h3
        obtain ⟨c, _, rfl⟩ := mem_map.mp h2; obtain ⟨u', _, hu'⟩ := mem_map.mp h3
        have hc2 := (perm_mid.symm c).2
        have := congrArg (fun z : Fin k => z.1) hu'
        rw [heT2_val, heT3_val] at this; omega
      have hsub : T1 ∪ T2 ∪ T3 ⊆ Finset.univ.filter fun t : Fin k => xs i ∈ A t := by
        intro t ht
        rw [mem_filter]
        refine ⟨mem_univ t, mem_image.mpr ⟨i, ?_, rfl⟩⟩
        rcases mem_union.mp ht with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := mem_map.mp h1
            have hu1 : (eT1 u).1 < f := by rw [heT1_val]; exact u.2
            have heq_u : (⟨(eT1 u).1, hu1⟩ : Fin f) = u := Fin.ext (heT1_val u)
            dsimp only [A_idx]; rw [dif_pos hu1, heq_u]
            exact (mem_filter.mp hu).2
          · obtain ⟨c, hc, rfl⟩ := mem_map.mp h2
            have hp2 := (perm_mid.symm c).2
            have hn1 : ¬ ((eT2 c).1 < f) := by rw [heT2_val]; omega
            have h2' : (eT2 c).1 < f + d := by rw [heT2_val]; omega
            dsimp only [A_idx]; rw [dif_neg hn1, dif_pos h2', mem_filter]
            refine ⟨mem_univ i, ?_⟩
            have hsub' : (⟨(eT2 c).1 - f, by omega⟩ : Fin d) = perm_mid.symm c := Fin.ext (by dsimp only; rw [heT2_val]; omega)
            rw [hsub', Equiv.apply_symm_apply]; exact hc
        · obtain ⟨u, hu, rfl⟩ := mem_map.mp h3
          have hu2 := u.2
          have hn1 : ¬ ((eT3 u).1 < f) := by rw [heT3_val]; omega
          have hn2 : ¬ ((eT3 u).1 < f + d) := by rw [heT3_val]; omega
          have h3' : (eT3 u).1 < f + d + l := by rw [heT3_val]; omega
          dsimp only [A_idx]; rw [dif_neg hn1, dif_neg hn2, dif_pos h3']
          have hsub' : (⟨(eT3 u).1 - (f + d), by omega⟩ : Fin l) = u := Fin.ext (by dsimp only; rw [heT3_val]; omega)
          rw [hsub']; exact (mem_filter.mp hu).2
      have hcardU : (T1 ∪ T2 ∪ T3).card = need_tot_i i := by
        rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
            card_union_of_disjoint hd12, card_map, card_map, card_map, hSc i]
      rw [← hcardU]
      exact card_le_card hsub
    · simp only [need, dif_neg hex]; exact Nat.zero_le _
  have hcap' : ∀ t : Fin k, ∀ v ∈ A t,
      (A t).card + min
        (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧
          ∀ b, c3 b = ord t' → v ∉ b.1).card
        (need v - 1) ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e =>
        ∀ b, c3 b = ord t → Disjoint e b.1).card := by
    intro t v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    rw [hA_card t, hneed_xs i]
    by_cases h1 : t.1 < f
    · simp only [A_idx, dif_pos h1] at hi ⊢
      rw [hord_lt_f t h1]
      have hle_t : (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧
          ∀ b, c3 b = ord t' → xs i ∉ b.1).card ≤ t.1 := by
        calc _ ≤ (Finset.univ.filter fun t' : Fin k => t'.1 < t.1).card :=
              card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩)
          _ = t.1 := by
              refine (Finset.card_bij (fun x _ => x.1)
                (fun x hx => Finset.mem_range.mpr (mem_filter.mp hx).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun n hn => ⟨⟨n, lt_trans (Finset.mem_range.mp hn) t.2⟩,
                  mem_filter.mpr ⟨mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)).trans (card_range _)
      have hc := hcap_first ⟨t.1, h1⟩ i hi
      dsimp only at hc
      omega
    · by_cases h2 : t.1 < f + d
      · simp only [A_idx, dif_neg h1, dif_pos h2] at hi ⊢
        rw [hord_mid_eq t (by omega) h2]
        set j : Fin d := ⟨t.1 - f, by omega⟩
        have hj_val : j.1 = t.1 - f := rfl
        have hj_lt : j.1 < d := j.2
        have hmemS : perm_mid j ∈ S i := (mem_filter.mp hi).2
        have hnf : perm_mid j ∉ forbid_mid i := Finset.disjoint_left.mp (hSd i) hmemS
        have hnd_pos : 0 < need_mid i := by
          rw [← hSc i]; exact Finset.card_pos.mpr ⟨perm_mid j, hmemS⟩
        have hio := hio_mid (perm_mid j) i hnf
        have ⟨hb1, hb2⟩ := hbal_ok M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i hnd_pos
        have hprev_le : (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧
            ∀ b, c3 b = ord t' → xs i ∉ b.1).card ≤ (f_avoid i).card + j.1 := by
          let Pset := Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧
            ∀ b, c3 b = ord t' → xs i ∉ b.1
          let P1 := Pset.filter fun t' => t'.1 < f
          let P2 := Pset.filter fun t' => ¬ t'.1 < f
          have hsp : P1.card + P2.card = Pset.card := card_filter_add_card_filter_not _
          have hP1 : P1.card ≤ (f_avoid i).card := by
            by_cases hf0 : f = 0
            · have hP1e : P1 = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro t' ht'
                have := (mem_filter.mp ht').2; omega
              rw [hP1e, card_empty]; exact Nat.zero_le _
            · refine Finset.card_le_card_of_injOn (fun t' => if h : t'.1 < f then (⟨t'.1, h⟩ : Fin f) else ⟨0, by omega⟩)
                (fun t' ht' => ?_) (fun a ha b hb heq => ?_)
              · have hlt : t'.1 < f := (mem_filter.mp (mem_coe.mp ht')).2
                change (if h : t'.1 < f then (⟨t'.1, h⟩ : Fin f) else ⟨0, by omega⟩) ∈ f_avoid i
                rw [dif_pos hlt]
                refine hf_avoid i ⟨t'.1, hlt⟩ fun b hb => ?_
                have hP := (mem_filter.mp (mem_filter.mp (mem_coe.mp ht')).1).2.2
                exact hP b (hb.trans (hord_lt_f t' hlt).symm)
              · have ha' : a.1 < f := (mem_filter.mp (mem_coe.mp ha)).2
                have hb' : b.1 < f := (mem_filter.mp (mem_coe.mp hb)).2
                simp only [dif_pos ha', dif_pos hb'] at heq
                exact Fin.ext (congrArg (fun z : Fin f => z.1) heq)
          have hP2 : P2.card ≤ j.1 := by
            refine (Finset.card_le_card_of_injOn (t := Finset.range j.1) (fun t' => t'.1 - f)
              (fun t' ht' => by
                have hlt : t'.1 < t.1 := (mem_filter.mp (mem_filter.mp (mem_coe.mp ht')).1).2.1
                have hge : ¬ t'.1 < f := (mem_filter.mp (mem_coe.mp ht')).2
                exact mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; rw [hj_val]; omega)))
              (fun a ha b hb heq => by
                have ha' : ¬ a.1 < f := (mem_filter.mp (mem_coe.mp ha)).2
                have hb' : ¬ b.1 < f := (mem_filter.mp (mem_coe.mp hb)).2
                dsimp only at heq
                exact Fin.ext (by omega))).trans (by rw [card_range])
          change Pset.card ≤ (f_avoid i).card + j.1
          omega
        change q + r + s = d at hqrs
        by_cases hjq : j.1 < q
        · have hM : (Finset.univ.filter fun i : Fin m => perm_mid j ∈ S i).card ≤ M := hleM j
          change M + min ((f_avoid i).card + (q - 1)) (need_tot_i i - 1) ≤ io_mid i at hb1
          change (Finset.univ.filter fun i : Fin m => perm_mid j ∈ S i).card +
            min (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧ ∀ b, c3 b = ord t' → xs i ∉ b.1).card
              (need_tot_i i - 1) ≤ _
          omega
        · have hM1 : (Finset.univ.filter fun i : Fin m => perm_mid j ∈ S i).card + 1 ≤ M :=
            hge_q j (by change q ≤ j.1; omega)
          have hrs_pos : 0 < r + s := by omega
          have hb2' : (M - 1) + (need_tot_i i - 1) ≤ io_mid i := hb2 hrs_pos
          change (Finset.univ.filter fun i : Fin m => perm_mid j ∈ S i).card +
            min (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧ ∀ b, c3 b = ord t' → xs i ∉ b.1).card
              (need_tot_i i - 1) ≤ _
          omega
      · by_cases h3 : t.1 < f + d + l
        · simp only [A_idx, dif_neg h1, dif_neg h2, dif_pos h3] at hi ⊢
          rw [hord_last_eq t (by omega) h3]
          have hc := hcap_last ⟨t.1 - (f + d), by omega⟩ i hi
          change (A_last ⟨t.1 - (f + d), by omega⟩).card + (need_tot_i i - 1) ≤ _ at hc
          omega
        · simp only [A_idx, dif_neg h1, dif_neg h2, dif_neg h3] at hi
          exact absurd hi (notMem_empty i)
  obtain ⟨N0, hsub, hmatch, hdisjB, hpdisj, hcov⟩ :=
    build_precover_dynamic L c3 ord need A hforb' hneed' hcap'
  refine ⟨N0, hsub, hmatch, hdisjB, hpdisj, fun i => ?_⟩
  have := hcov (xs i)
  rwa [hneed_xs i] at this

set_option maxHeartbeats 800000 in
lemma no_over_n4_eq_8 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    {k : ℕ} (hk8 : 8 ≤ k) (hk9 : k ≤ 9)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 N : Fin k → Finset Block13)
    (hVN :
      let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
      (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card))
    (hNmin :
      let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
      ∀ N' : Fin k → Finset Block13,
      ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧
       (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
       (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧
       (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
       (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤
         ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card)) →
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card - (13 - k))) +
        (78 - (Finset.univ.biUnion N).card) ≤
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card - (13 - k))) +
        (78 - (Finset.univ.biUnion N').card))
    (hpick : ∀ u : Fin 13,
      let rem := fun v : Fin 13 => ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
      let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
      let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
      let nbrU := Finset.univ.filter fun w : Fin 13 => ({u, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
      d4 u = 2 → d3 u = 0 → 14 - k ≤ rem u →
      (∀ w ∈ nbrU, 2 * d4 w + d3 w ≤ 19 - k - rem u) →
      ∃ w ∈ nbrU, (d4 w + d3 w) + (8 - rem u) < rem u + k - 8) :
    ∀ u : Fin 13,
      u ∉ Finset.univ.filter (fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1) →
      ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 13 - k := by
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let rem := fun v : Fin 13 => ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  intro u huP
  by_contra hgt
  have hu_over : 14 - k ≤ rem u := by change ¬ rem u ≤ 13 - k at hgt; omega
  have hd4u_ge2 : 2 ≤ d4 u := by
    by_contra hlt; exact huP (mem_filter.mpr ⟨mem_univ u, by change d4 u ≤ 1; omega⟩)
  have h12u := deg_eq_12_gen L hsize hlin hcov hb4 u
  change (L.filter fun b => b.card = 2 ∧ u ∈ b).card + 3 * d4 u + 2 * d3 u = 12 at h12u
  have hrem_le_d2u : rem u ≤ (L.filter fun b => b.card = 2 ∧ u ∈ b).card := card_le_card sdiff_subset
  have hd4u : d4 u = 2 := by omega
  have hd3u : d3 u = 0 := by omega
  have hob := overload_bounds L hsize hlin hcov hb4 (by omega) c3 hc3 N0 N P hVN hNmin hu_over
  dsimp only at hob
  obtain ⟨hnbr_card, hmax_ineq, hswap_ineq⟩ := hob
  let nbrU := Finset.univ.filter fun w : Fin 13 => ({u, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
  let BAD := (P ∪ Finset.univ.filter fun z : Fin 13 => 13 - k ≤ rem z).erase u
  have hnbr_card' : nbrU.card = rem u := hnbr_card
  have hw_rem_pos : ∀ w ∈ nbrU, 1 ≤ rem w := by
    intro w hw
    obtain ⟨he2, henu⟩ := mem_sdiff.mp (mem_filter.mp hw).2
    obtain ⟨heL, hec2⟩ := mem_filter.mp he2
    exact Finset.card_pos.mpr ⟨{u, w}, mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2, mem_insert_of_mem (mem_singleton_self w)⟩, henu⟩⟩
  have hw_wbound : ∀ w ∈ nbrU, 2 * d4 w + d3 w ≤ 19 - k - rem u := by
    intro w hw
    have h1 : rem u + rem w + (2 * d4 u + d3 u) + (2 * d4 w + d3 w) ≤ 24 - k := hmax_ineq w hw
    have h2 := hw_rem_pos w hw
    omega
  have hd4_eq : ∀ v : Fin 13, (L4.filter fun b => v ∈ b).card = d4 v := fun v => by
    dsimp only [L4, d4]; congr 1; ext b; simp only [mem_filter]
    exact ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩⟩
  have hmagic := magic_L4_identities L hsize hlin hcov hb4
  dsimp only at hmagic
  obtain ⟨hm1, hm2, _, _⟩ := hmagic
  let w0 := (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card
  let w1 := (Finset.univ.filter fun v : Fin 13 => d4 v = 1).card
  let W2 := Finset.univ.filter fun v : Fin 13 => d4 v = 2
  let k3 := (Finset.univ.filter fun v : Fin 13 => d4 v = 3).card
  let k4 := (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card
  have hfilt_eq : ∀ m : ℕ, (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = m) =
      (Finset.univ.filter fun v : Fin 13 => d4 v = m) := fun m => by
    ext v; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => (hd4_eq v).symm.trans h, fun h => (hd4_eq v).trans h⟩
  rw [hfilt_eq 0, hfilt_eq 1, hfilt_eq 2, hfilt_eq 3, hfilt_eq 4] at hm1
  rw [hfilt_eq 1, hfilt_eq 2, hfilt_eq 3, hfilt_eq 4] at hm2
  have hk4_le2 : k4 ≤ 2 := k4_le_two_of_n4_le_8 L hlin (by omega)
  have hP_card_eq : P.card = w0 + w1 := by
    have hsp : P = (Finset.univ.filter fun v : Fin 13 => d4 v = 0) ∪
        (Finset.univ.filter fun v : Fin 13 => d4 v = 1) := by
      ext v; simp only [P, mem_filter, mem_union, mem_univ, true_and]; omega
    have hd : Disjoint (Finset.univ.filter fun v : Fin 13 => d4 v = 0)
        (Finset.univ.filter fun v : Fin 13 => d4 v = 1) := by
      rw [Finset.disjoint_left]; intro v h0 h1
      have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
    rw [hsp, card_union_of_disjoint hd]
  have h2P_W2 : 2 * P.card + W2.card ≤ 9 := by
    change w0 + w1 + W2.card + k3 + k4 = 13 at hm1
    change w1 + 2 * W2.card + 3 * k3 + 4 * k4 = 4 * (L.filter fun b => b.card = 4).card at hm2
    omega
  have hBAD_sub : BAD ⊆ P ∪ ((W2.erase u) \ nbrU) := by
    intro z hz
    obtain ⟨hzu, hzPU⟩ := mem_erase.mp hz
    rcases mem_union.mp hzPU with hzP | hzZ
    · exact mem_union_left _ hzP
    · by_cases hzP : z ∈ P
      · exact mem_union_left _ hzP
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzu, mem_filter.mpr ⟨mem_univ z, ?_⟩⟩, ?_⟩)
        · have hz_rem : 13 - k ≤ rem z := (mem_filter.mp hzZ).2
          have hz_d2 : rem z ≤ (L.filter fun b => b.card = 2 ∧ z ∈ b).card := card_le_card sdiff_subset
          have h12z := deg_eq_12_gen L hsize hlin hcov hb4 z
          change _ + 3 * d4 z + 2 * d3 z = 12 at h12z
          have hge2 : 2 ≤ d4 z := by by_contra hlt; exact hzP (mem_filter.mpr ⟨mem_univ z, by omega⟩)
          omega
        · intro hz_nbr
          have h1 : rem u + rem z + (2 * d4 u + d3 u) + (2 * d4 z + d3 z) ≤ 24 - k := hmax_ineq z hz_nbr
          have hz_rem : 13 - k ≤ rem z := (mem_filter.mp hzZ).2
          have hge2 : 2 ≤ d4 z := by by_contra hlt; exact hzP (mem_filter.mpr ⟨mem_univ z, by omega⟩)
          omega
  have hnbr_sub : nbrU ⊆ P ∪ (W2.erase u) := by
    intro w hw
    have hwu : w ≠ u := by
      intro rfl
      have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).2).1).2
      rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
    have hwb := hw_wbound w hw
    by_cases hwP : w ∈ P
    · exact mem_union_left _ hwP
    · have hge2 : 2 ≤ d4 w := by by_contra hlt; exact hwP (mem_filter.mpr ⟨mem_univ w, by omega⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨hwu, mem_filter.mpr ⟨mem_univ w, by omega⟩⟩)
  have huW2 : u ∈ W2 := mem_filter.mpr ⟨mem_univ u, hd4u⟩
  have hBAD_le : BAD.card ≤ 8 - rem u := by
    have h1 : BAD.card ≤ P.card + ((W2.erase u) \ nbrU).card :=
      (card_le_card hBAD_sub).trans (card_union_le _ _)
    have h2 := card_sdiff_add_card_inter (W2.erase u) nbrU
    have h3 : (nbrU ∩ (W2.erase u)).card + (nbrU ∩ P).card ≥ nbrU.card := by
      have hsp : nbrU ⊆ (nbrU ∩ (W2.erase u)) ∪ (nbrU ∩ P) := fun w hw => by
        rcases mem_union.mp (hnbr_sub hw) with hp | hw2
        · exact mem_union_right _ (mem_inter.mpr ⟨hw, hp⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, hw2⟩)
      exact (card_le_card hsp).trans (card_union_le _ _)
    have h4 : (nbrU ∩ P).card ≤ P.card := card_le_card inter_subset_right
    have h5 : (W2.erase u).card = W2.card - 1 := card_erase_of_mem huW2
    have h6 : (nbrU ∩ W2.erase u).card = ((W2.erase u) ∩ nbrU).card := by rw [inter_comm]
    have hW2_pos : 1 ≤ W2.card := Finset.card_pos.mpr ⟨u, huW2⟩
    omega
  obtain ⟨w₁, hw₁, hlt⟩ := hpick u hd4u hd3u hu_over hw_wbound
  have hlt' : (d4 w₁ + d3 w₁) + (8 - rem u) < rem u + k - 8 := hlt
  have hsw : (rem u + k - 12 + (2 * d4 u + d3 u)) - (d4 w₁ + d3 w₁) ≤ (BAD.erase w₁).card := hswap_ineq w₁ hw₁
  have her : (BAD.erase w₁).card ≤ BAD.card := card_le_card (erase_subset _ _)
  omega

set_option maxHeartbeats 800000 in
lemma no_over_n4_eq_7_clique (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 7)
    (hn3 : (L.filter fun b => b.card = 3).card = 1)
    {b3 : Block13} (hb3 : b3 ∈ L.filter fun b => b.card = 3)
    (hb3_hits_all : ∀ a ∈ L.filter fun b => b.card = 4, (a ∩ b3).Nonempty)
    (hc2_42 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 N : Fin 8 → Finset Block13)
    (hVN :
      let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
      (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card))
    (hNmin :
      let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
      ∀ N' : Fin 8 → Finset Block13,
      ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧
       (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
       (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧
       (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
       (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤
         ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card)) →
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card - (13 - 8))) +
        (78 - (Finset.univ.biUnion N).card) ≤
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card - (13 - 8))) +
        (78 - (Finset.univ.biUnion N').card)) :
    ∀ u : Fin 13,
      u ∉ Finset.univ.filter (fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1) →
      ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 13 - 8 := by
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let rem := fun v : Fin 13 => ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  intro u huP
  by_contra hgt
  have hu_over : 14 - 8 ≤ rem u := by change ¬ rem u ≤ 13 - 8 at hgt; omega
  have hd4u_ge2 : 2 ≤ d4 u := by by_contra hlt; exact huP (mem_filter.mpr ⟨mem_univ u, by change d4 u ≤ 1; omega⟩)
  have h12u := deg_eq_12_gen L hsize hlin hcov hb4 u
  change (L.filter fun b => b.card = 2 ∧ u ∈ b).card + 3 * d4 u + 2 * d3 u = 12 at h12u
  have hrem_le_d2u : rem u ≤ (L.filter fun b => b.card = 2 ∧ u ∈ b).card := card_le_card sdiff_subset
  have hd4u : d4 u = 2 := by omega
  have hd3u : d3 u = 0 := by omega
  have hremu : rem u = 6 := by omega
  have hob := overload_bounds L hsize hlin hcov hb4 (by omega) c3 hc3 N0 N P hVN hNmin hu_over
  dsimp only at hob
  obtain ⟨hnbr_card, hmax_ineq, hswap_ineq⟩ := hob
  let nbrU := Finset.univ.filter fun w : Fin 13 => ({u, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
  let BAD := (P ∪ Finset.univ.filter fun z : Fin 13 => 13 - 8 ≤ rem z).erase u
  have hnbr_card' : nbrU.card = 6 := by change nbrU.card = rem u at hnbr_card; omega
  have hL3_sing : L.filter (fun b => b.card = 3) = {b3} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hb3, fun b hb => by
      by_contra hne
      have h2 := card_le_card (show ({b, b3} : Finset Block13) ⊆ L.filter fun b => b.card = 3 by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact hb
        · rw [mem_singleton.mp hx]; exact hb3)
      rw [card_pair hne] at h2; omega⟩
  have hd3_eq : ∀ v : Fin 13, d3 v = if v ∈ b3 then 1 else 0 := fun v => by
    have heq : L.filter (fun b => b.card = 3 ∧ v ∈ b) = (L.filter fun b => b.card = 3).filter fun b => v ∈ b := by
      ext b; simp only [mem_filter]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    dsimp only [d3]; rw [heq, hL3_sing]
    by_cases hv : v ∈ b3
    · simp only [filter_singleton, if_pos hv, card_singleton, if_pos hv]
    · simp only [filter_singleton, if_neg hv, card_empty, if_neg hv]
  have hd4_eq : ∀ v : Fin 13, (L4.filter fun b => v ∈ b).card = d4 v := fun v => by
    dsimp only [L4, d4]; congr 1; ext b; simp only [mem_filter]
    exact ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩⟩
  have hsum_b3 : ∑ v ∈ b3, d4 v = 7 := by
    have hdisj : (b3 : Set (Fin 13)).PairwiseDisjoint (fun v => L4.filter fun a => v ∈ a) := by
      intro x hx y hy hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro a hax hay
      have haL : a ∈ L := (mem_filter.mp (mem_filter.mp hax).1).1
      have ha4 : a.card = 4 := (mem_filter.mp (mem_filter.mp hax).1).2
      have hne : a ≠ b3 := fun h => by rw [h, (mem_filter.mp hb3).2] at ha4; omega
      have hsub : ({x, y} : Block13) ⊆ a ∩ b3 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨(mem_filter.mp hax).2, hx⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hay).2, hy⟩
      have h2 := (card_pair hxy).symm.trans_le (card_le_card hsub)
      have h1 := hlin a haL b3 (mem_filter.mp hb3).1 hne
      omega
    have hunion : b3.biUnion (fun v => L4.filter fun a => v ∈ a) = L4 := by
      ext a
      rw [mem_biUnion]
      constructor
      · rintro ⟨_, _, ha⟩; exact (mem_filter.mp ha).1
      · intro ha
        obtain ⟨v, hv⟩ := hb3_hits_all a ha
        obtain ⟨hva, hvb3⟩ := mem_inter.mp hv
        exact ⟨v, hvb3, mem_filter.mpr ⟨ha, hva⟩⟩
    have hc := card_biUnion hdisj
    rw [hunion] at hc
    have hL4c : L4.card = 7 := hn4
    rw [hL4c] at hc
    exact (sum_congr rfl fun v _ => (hd4_eq v).symm).trans hc.symm
  have hb3_d4_le3 : ∀ v ∈ b3, d4 v ≤ 3 := fun v hv => by
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    change _ + 3 * d4 v + 2 * d3 v = 12 at h12
    have h3 : d3 v = 1 := by rw [hd3_eq v, if_pos hv]
    omega
  have hb3_d4_ge1 : ∀ v ∈ b3, 1 ≤ d4 v := by
    intro v hv
    by_contra h0
    have hdv0 : d4 v = 0 := by omega
    have h1 : ∑ x ∈ b3.erase v, d4 x = 7 := by
      have := add_sum_erase b3 d4 hv; omega
    have h2 : ∑ x ∈ b3.erase v, d4 x ≤ ∑ _x ∈ b3.erase v, 3 :=
      sum_le_sum fun x hx => hb3_d4_le3 x (mem_erase.mp hx).2
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, (mem_filter.mp hb3).2] at h2
    omega
  have hb3_P_le1 : (b3 ∩ P).card ≤ 1 := by
    by_contra hgt1
    have h2 : 2 ≤ (b3 ∩ P).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hScard
    have hx : x ∈ b3 ∩ P := hSsub (mem_insert_self x {y})
    have hy : y ∈ b3 ∩ P := hSsub (mem_insert_of_mem (mem_singleton_self y))
    have hxb3 := (mem_inter.mp hx).1; have hyb3 := (mem_inter.mp hy).1
    have hdx : d4 x ≤ 1 := (mem_filter.mp (mem_inter.mp hx).2).2
    have hdy : d4 y ≤ 1 := (mem_filter.mp (mem_inter.mp hy).2).2
    have hrest : ((b3.erase x).erase y).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyb3⟩), card_erase_of_mem hxb3, (mem_filter.mp hb3).2]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrest
    have hzb3 : z ∈ b3 := (mem_erase.mp (mem_erase.mp (hz_eq ▸ mem_singleton_self z)).2).2
    have hdz : d4 z ≤ 3 := hb3_d4_le3 z hzb3
    have h1 := add_sum_erase b3 d4 hxb3
    have h2' := add_sum_erase (b3.erase x) d4 (mem_erase.mpr ⟨hxy.symm, hyb3⟩)
    rw [hz_eq, sum_singleton] at h2'
    omega
  have hmagic := magic_L4_identities L hsize hlin hcov hb4
  dsimp only at hmagic
  obtain ⟨hm1, hm2, hm3, _⟩ := hmagic
  let w0 := (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card
  let w1 := (Finset.univ.filter fun v : Fin 13 => d4 v = 1).card
  let W2 := Finset.univ.filter fun v : Fin 13 => d4 v = 2
  let k3 := (Finset.univ.filter fun v : Fin 13 => d4 v = 3).card
  let k4 := (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card
  have hfilt_eq : ∀ m : ℕ, (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = m) =
      (Finset.univ.filter fun v : Fin 13 => d4 v = m) := fun m => by
    ext v; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => (hd4_eq v).symm.trans h, fun h => (hd4_eq v).trans h⟩
  rw [hfilt_eq 0, hfilt_eq 1, hfilt_eq 2, hfilt_eq 3, hfilt_eq 4] at hm1
  rw [hfilt_eq 1, hfilt_eq 2, hfilt_eq 3, hfilt_eq 4] at hm2
  rw [hfilt_eq 2, hfilt_eq 3, hfilt_eq 4] at hm3
  have hk4_le2 : k4 ≤ 2 := k4_le_two_of_n4_le_8 L hlin (by omega)
  have hk3_pos : 1 ≤ k3 := by
    by_contra h0
    have hall2 : ∀ v ∈ b3, d4 v ≤ 2 := fun v hv => by
      have h3 := hb3_d4_le3 v hv
      by_contra hgt2
      have hpos : 1 ≤ k3 := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, by omega⟩⟩
      omega
    have hle6 : ∑ v ∈ b3, d4 v ≤ ∑ _v ∈ b3, 2 := sum_le_sum hall2
    rw [sum_const, smul_eq_mul, (mem_filter.mp hb3).2] at hle6
    omega
  have hP_card_eq : P.card = w0 + w1 := by
    have hsp : P = (Finset.univ.filter fun v : Fin 13 => d4 v = 0) ∪
        (Finset.univ.filter fun v : Fin 13 => d4 v = 1) := by
      ext v; simp only [P, mem_filter, mem_union, mem_univ, true_and]; omega
    have hd : Disjoint (Finset.univ.filter fun v : Fin 13 => d4 v = 0)
        (Finset.univ.filter fun v : Fin 13 => d4 v = 1) := by
      rw [Finset.disjoint_left]; intro v h0 h1
      have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
    rw [hsp, card_union_of_disjoint hd]
  change w0 + w1 + W2.card + k3 + k4 = 13 at hm1
  change w1 + 2 * W2.card + 3 * k3 + 4 * k4 = 4 * (L.filter fun b => b.card = 4).card at hm2
  change 2 * W2.card + 6 * k3 + 12 * k4 = ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card at hm3
  have hBAD_sub : BAD ⊆ P ∪ ((W2.erase u) \ nbrU) := by
    intro z hz
    obtain ⟨hzu, hzPU⟩ := mem_erase.mp hz
    rcases mem_union.mp hzPU with hzP | hzZ
    · exact mem_union_left _ hzP
    · by_cases hzP : z ∈ P
      · exact mem_union_left _ hzP
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzu, mem_filter.mpr ⟨mem_univ z, ?_⟩⟩, ?_⟩)
        · have hz_rem : 5 ≤ rem z := (mem_filter.mp hzZ).2
          have hz_d2 : rem z ≤ (L.filter fun b => b.card = 2 ∧ z ∈ b).card := card_le_card sdiff_subset
          have h12z := deg_eq_12_gen L hsize hlin hcov hb4 z
          change _ + 3 * d4 z + 2 * d3 z = 12 at h12z
          have hge2 : 2 ≤ d4 z := by by_contra hlt; exact hzP (mem_filter.mpr ⟨mem_univ z, by omega⟩)
          omega
        · intro hz_nbr
          have h1 : rem u + rem z + (2 * d4 u + d3 u) + (2 * d4 z + d3 z) ≤ 16 := hmax_ineq z hz_nbr
          have hz_rem : 5 ≤ rem z := (mem_filter.mp hzZ).2
          have hge2 : 2 ≤ d4 z := by by_contra hlt; exact hzP (mem_filter.mpr ⟨mem_univ z, by omega⟩)
          omega
  have hw_rem_pos : ∀ w ∈ nbrU, 1 ≤ rem w := fun w hw => by
    obtain ⟨he2, henu⟩ := mem_sdiff.mp (mem_filter.mp hw).2
    obtain ⟨heL, hec2⟩ := mem_filter.mp he2
    exact Finset.card_pos.mpr ⟨{u, w}, mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2, mem_insert_of_mem (mem_singleton_self w)⟩, henu⟩⟩
  have hnbr_sub : nbrU ⊆ P ∪ (W2.erase u) := by
    intro w hw
    have hwu : w ≠ u := by
      intro rfl
      have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).2).1).2
      rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
    have h1 : rem u + rem w + (2 * d4 u + d3 u) + (2 * d4 w + d3 w) ≤ 16 := hmax_ineq w hw
    have h2 := hw_rem_pos w hw
    by_cases hwP : w ∈ P
    · exact mem_union_left _ hwP
    · have hge2 : 2 ≤ d4 w := by by_contra hlt; exact hwP (mem_filter.mpr ⟨mem_univ w, by omega⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨hwu, mem_filter.mpr ⟨mem_univ w, by omega⟩⟩)
  have huW2 : u ∈ W2 := mem_filter.mpr ⟨mem_univ u, hd4u⟩
  have hBAD_bound : BAD.card + 7 ≤ P.card + W2.card + (nbrU ∩ P).card := by
    have h1 : BAD.card ≤ P.card + ((W2.erase u) \ nbrU).card :=
      (card_le_card hBAD_sub).trans (card_union_le _ _)
    have h2 := card_sdiff_add_card_inter (W2.erase u) nbrU
    have h3 : (nbrU ∩ (W2.erase u)).card + (nbrU ∩ P).card ≥ nbrU.card := by
      have hsp : nbrU ⊆ (nbrU ∩ (W2.erase u)) ∪ (nbrU ∩ P) := fun w hw => by
        rcases mem_union.mp (hnbr_sub hw) with hp | hw2
        · exact mem_union_right _ (mem_inter.mpr ⟨hw, hp⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, hw2⟩)
      exact (card_le_card hsp).trans (card_union_le _ _)
    have h5 : (W2.erase u).card = W2.card - 1 := card_erase_of_mem huW2
    have h6 : (nbrU ∩ W2.erase u).card = ((W2.erase u) ∩ nbrU).card := by rw [inter_comm]
    have hW2_pos : 1 ≤ W2.card := Finset.card_pos.mpr ⟨u, huW2⟩
    omega
  by_cases hexP : ∃ w₁ ∈ nbrU ∩ P, w₁ ∉ b3
  · obtain ⟨w₁, hw₁, hw₁b3⟩ := hexP
    obtain ⟨hw₁n, hw₁P⟩ := mem_inter.mp hw₁
    have hw₁B : w₁ ∈ BAD := mem_erase.mpr ⟨by intro rfl; exact huP hw₁P, mem_union_left _ hw₁P⟩
    have her : (BAD.erase w₁).card = BAD.card - 1 := card_erase_of_mem hw₁B
    have hd3w : d3 w₁ = 0 := by rw [hd3_eq w₁, if_neg hw₁b3]
    have hd4w : d4 w₁ ≤ 1 := (mem_filter.mp hw₁P).2
    have hsw : (rem u + 8 - 12 + (2 * d4 u + d3 u)) - (d4 w₁ + d3 w₁) ≤ (BAD.erase w₁).card := hswap_ineq w₁ hw₁n
    have hpin : (nbrU ∩ P).card ≤ P.card := card_le_card inter_subset_right
    -- Note: if `w₁` has `d4 w₁ = 0` then `6 - 0 = 6 > 4`, if `d4 w₁ = 1` then `w1 ≥ 1` so `2*P + W2 ≤ 12` => `BAD - 1 ≤ 4 < 5`!
    have h2P_W2_le12 : 2 * P.card + W2.card ≤ 12 := by omega
    omega
  · have hpin_le1 : (nbrU ∩ P).card ≤ 1 := by
      have hsub : nbrU ∩ P ⊆ b3 ∩ P := fun w hw => by
        have hwb3 : w ∈ b3 := by by_contra hnb; exact hexP ⟨w, hw, hnb⟩
        exact mem_inter.mpr ⟨hwb3, (mem_inter.mp hw).2⟩
      exact (card_le_card hsub).trans hb3_P_le1
    have hBAD_le3 : BAD.card ≤ 3 := by
      by_cases hw0 : w0 = 0
      · omega
      · by_cases hw1 : w1 = 0
        · have hpin0 : (nbrU ∩ P).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro w hw
            have hwb3 : w ∈ b3 := by by_contra hnb; exact hexP ⟨w, hw, hnb⟩
            have hd4w1 := hb3_d4_ge1 w hwb3
            have hd4wle1 : d4 w ≤ 1 := (mem_filter.mp (mem_inter.mp hw).2).2
            have hpos : 1 ≤ w1 := Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, by omega⟩⟩
            omega
          omega
        · omega
    have hne : (nbrU \ b3).Nonempty := by
      have h1 := card_sdiff_add_card_inter nbrU b3
      have h2 : (nbrU ∩ b3).card ≤ b3.card := card_le_card inter_subset_right
      have h3 : b3.card = 3 := (mem_filter.mp hb3).2
      exact Finset.card_pos.mp (by omega)
    obtain ⟨w₁, hw₁⟩ := hne
    obtain ⟨hw₁n, hw₁b3⟩ := mem_sdiff.mp hw₁
    have hd3w : d3 w₁ = 0 := by rw [hd3_eq w₁, if_neg hw₁b3]
    have h1 : rem u + rem w₁ + (2 * d4 u + d3 u) + (2 * d4 w₁ + d3 w₁) ≤ 16 := hmax_ineq w₁ hw₁n
    have h2 := hw_rem_pos w₁ hw₁n
    have hsw : (rem u + 8 - 12 + (2 * d4 u + d3 u)) - (d4 w₁ + d3 w₁) ≤ (BAD.erase w₁).card := hswap_ineq w₁ hw₁n
    have her : (BAD.erase w₁).card ≤ BAD.card := card_le_card (erase_subset _ _)
    omega



/- ## Shared Helpers for `n_4 ∈ {7, 8}` -/

lemma avail_L2_ge_sub_sdiff (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (v : Fin 13) (c : Fin k) (U : Finset (Fin 13))
    (hU : ∀ b, c3 b = c → b.1 ⊆ U)
    (hvU : v ∉ U)
    (B : Finset (Fin 13))
    (hB : B = ∅ ∨ (B ∈ L ∧ 3 ≤ B.card ∧ v ∈ B)) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (U \ B).card ≤
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e =>
      ∀ b, c3 b = c → Disjoint e b.1).card := by
  let E := L.filter fun e => e.card = 2 ∧ v ∈ e
  let Egood := E.filter fun e => ∀ b, c3 b = c → Disjoint e b.1
  let Ebad := E.filter fun e => ¬ ∀ b, c3 b = c → Disjoint e b.1
  have hsp : Egood.card + Ebad.card = E.card := card_filter_add_card_filter_not _
  suffices hbad : Ebad.card ≤ (U \ B).card by
    change E.card - (U \ B).card ≤ Egood.card; omega
  have hother : ∀ e ∈ Ebad, ∃ w ∈ U \ B, e = {v, w} := by
    intro e he
    obtain ⟨heE, hndisj⟩ := mem_filter.mp he
    obtain ⟨heL, hec2, hve⟩ := mem_filter.mp heE
    push Not at hndisj
    obtain ⟨b, hbc, hnd⟩ := hndisj
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨w, hwe, hwb⟩ := hnd
    have hwU : w ∈ U := hU b hbc hwb
    have hvw : w ≠ v := fun h => hvU (h ▸ hwU)
    have he_eq : e = {v, w} := by
      have hsub : ({v, w} : Block13) ⊆ e := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact hve
        · rw [mem_singleton.mp hx]; exact hwe
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hvw.symm, hec2])).symm
    have hwB : w ∉ B := by
      rcases hB with rfl | ⟨hBL, hB3, hvB⟩
      · exact notMem_empty w
      · intro hwB
        have hne : e ≠ B := fun h => by rw [h] at hec2; omega
        have h2 : 2 ≤ (e ∩ B).card := by
          have hsub : ({v, w} : Block13) ⊆ e ∩ B := by
            intro x hx; rcases mem_insert.mp hx with rfl | hx
            · exact mem_inter.mpr ⟨hve, hvB⟩
            · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hwe, hwB⟩
          exact (by rw [card_pair hvw.symm] : 2 ≤ ({v, w} : Block13).card).trans (card_le_card hsub)
        have h1 := hlin e heL B hBL hne
        omega
    exact ⟨w, mem_sdiff.mpr ⟨hwU, hwB⟩, he_eq⟩
  refine Finset.card_le_card_of_injOn
    (fun e => if h : e ∈ Ebad then (hother e h).choose else v)
    (fun e he => by
      have he' : e ∈ Ebad := mem_coe.mp he
      simp only [dif_pos he']
      exact mem_coe.mpr (hother e he').choose_spec.1)
    (fun e₁ he₁ e₂ he₂ heq => by
      have h1 : e₁ ∈ Ebad := mem_coe.mp he₁
      have h2 : e₂ ∈ Ebad := mem_coe.mp he₂
      simp only [dif_pos h1, dif_pos h2] at heq
      rw [(hother e₁ h1).choose_spec.2, (hother e₂ h2).choose_spec.2, heq])

lemma avail_L2_ge_1blk (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (v : Fin 13) (c : Fin k) (b0 : Block13)
    (hb0 : ∀ b, c3 b = c → b.1 = b0) (hv : v ∉ b0) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - b0.card ≤
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e =>
      ∀ b, c3 b = c → Disjoint e b.1).card := by
  have := avail_L2_ge_sub_sdiff L hlin c3 v c b0 (fun b h => (hb0 b h) ▸ Subset.rfl) hv ∅ (Or.inl rfl)
  simpa using this

lemma avail_L2_ge_1blk_inter (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (v : Fin 13) (c : Fin k) (b0 B : Block13)
    (hb0 : ∀ b, c3 b = c → b.1 = b0) (hv : v ∉ b0)
    (hBL : B ∈ L) (hB3 : 3 ≤ B.card) (hvB : v ∈ B) (hint : (b0 ∩ B).Nonempty) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (b0.card - 1) ≤
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e =>
      ∀ b, c3 b = c → Disjoint e b.1).card := by
  have h1 := avail_L2_ge_sub_sdiff L hlin c3 v c b0 (fun b h => (hb0 b h) ▸ Subset.rfl) hv B (Or.inr ⟨hBL, hB3, hvB⟩)
  have h2 := card_sdiff_add_card_inter b0 B
  have h3 : 1 ≤ (b0 ∩ B).card := Finset.card_pos.mpr hint
  omega

lemma avail_L2_ge_2blk (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (v : Fin 13) (c : Fin k) (b1 b2 : Block13)
    (hb : ∀ b, c3 b = c → b.1 = b1 ∨ b.1 = b2) (hv1 : v ∉ b1) (hv2 : v ∉ b2) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (b1.card + b2.card) ≤
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e =>
      ∀ b, c3 b = c → Disjoint e b.1).card := by
  have hU : ∀ b, c3 b = c → b.1 ⊆ b1 ∪ b2 := fun b h => by
    rcases hb b h with h1 | h2
    · rw [h1]; exact subset_union_left
    · rw [h2]; exact subset_union_right
  have hvU : v ∉ b1 ∪ b2 := fun h => by rcases mem_union.mp h with h1 | h2; exact hv1 h1; exact hv2 h2
  have h1 := avail_L2_ge_sub_sdiff L hlin c3 v c (b1 ∪ b2) hU hvU ∅ (Or.inl rfl)
  have h2 : (b1 ∪ b2).card ≤ b1.card + b2.card := card_union_le b1 b2
  simp only [sdiff_empty] at h1
  omega

lemma avail_L2_ge_2blk_inter (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (v : Fin 13) (c : Fin k) (b1 b2 B : Block13)
    (hb : ∀ b, c3 b = c → b.1 = b1 ∨ b.1 = b2) (hv1 : v ∉ b1) (hv2 : v ∉ b2)
    (hBL : B ∈ L) (hB3 : 3 ≤ B.card) (hvB : v ∈ B) (hint : (b1 ∩ B).Nonempty) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (b1.card + b2.card - 1) ≤
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e =>
      ∀ b, c3 b = c → Disjoint e b.1).card := by
  have hU : ∀ b, c3 b = c → b.1 ⊆ b1 ∪ b2 := fun b h => by
    rcases hb b h with h1 | h2
    · rw [h1]; exact subset_union_left
    · rw [h2]; exact subset_union_right
  have hvU : v ∉ b1 ∪ b2 := fun h => by rcases mem_union.mp h with h1 | h2; exact hv1 h1; exact hv2 h2
  have h1 := avail_L2_ge_sub_sdiff L hlin c3 v c (b1 ∪ b2) hU hvU B (Or.inr ⟨hBL, hB3, hvB⟩)
  have h2 := card_sdiff_add_card_inter (b1 ∪ b2) B
  have h3 : (b1 ∪ b2).card ≤ b1.card + b2.card := card_union_le b1 b2
  have h4 : 1 ≤ ((b1 ∪ b2) ∩ B).card := by
    obtain ⟨x, hx⟩ := hint
    exact Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩⟩
  omega

lemma exists_perm_of_inj {n r : ℕ} (hr : r ≤ n) (f : Fin r → Fin n) (hf : Function.Injective f) :
    ∃ p : Fin n ≃ Fin n, ∀ j : Fin r, p ⟨j.1, lt_of_lt_of_le j.2 hr⟩ = f j := by
  induction r with
  | zero => exact ⟨Equiv.refl _, fun j => Fin.elim0 j⟩
  | succ r ih =>
    have hf' : Function.Injective (fun j : Fin r => f j.castSucc) :=
      fun a b h => Fin.castSucc_injective r (hf h)
    obtain ⟨p0, hp0⟩ := ih (Nat.le_of_succ_le hr) (fun j => f j.castSucc) hf'
    let q : Fin n := p0.symm (f ⟨r, Nat.lt_succ_self r⟩)
    let rfin : Fin n := ⟨r, hr⟩
    refine ⟨(Equiv.swap rfin q).trans p0, fun j => ?_⟩
    by_cases hlt : j.1 < r
    · have hne1 : (⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin n) ≠ rfin := fun h => by
        have := congrArg (fun z : Fin n => z.1) h; dsimp only [rfin] at this; omega
      have hne2 : (⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin n) ≠ q := fun h => by
        have h1 : p0 ⟨j.1, lt_of_lt_of_le j.2 hr⟩ = f ⟨r, Nat.lt_succ_self r⟩ := by
          rw [h]; exact p0.apply_symm_apply _
        have h2 : p0 ⟨j.1, lt_of_lt_of_le j.2 hr⟩ = f (⟨j.1, hlt⟩ : Fin r).castSucc := hp0 ⟨j.1, hlt⟩
        have h3 := hf (h2.symm.trans h1)
        have := congrArg (fun z : Fin (r + 1) => z.1) h3; rw [Fin.val_castSucc] at this; dsimp only at this; omega
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hjeq : (⟨j.1, hlt⟩ : Fin r).castSucc = j := Fin.ext rfl
      rw [← hjeq]; exact hp0 ⟨j.1, hlt⟩
    · have hjr : j.1 = r := by have := j.2; omega
      have hjeq : (⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin n) = rfin := Fin.ext hjr
      rw [hjeq]
      simp only [Equiv.trans_apply, Equiv.swap_apply_left, q, Equiv.apply_symm_apply]
      congr 1; exact Fin.ext hjr.symm

lemma enum_partition_2 {α : Type*} [DecidableEq α] (A B : Finset α) (hdisj : Disjoint A B) :
    ∃ xs : Fin (A.card + B.card) → α,
      Function.Injective xs ∧
      (∀ x, x ∈ A ∪ B ↔ ∃ i, xs i = x) ∧
      (∀ i, xs i ∈ A ↔ i.1 < A.card) ∧
      (∀ i, xs i ∈ B ↔ A.card ≤ i.1) := by
  let eA : Fin A.card ≃ ↑A := A.equivFin.symm
  let eB : Fin B.card ≃ ↑B := B.equivFin.symm
  let xs : Fin (A.card + B.card) → α := fun i =>
    if h : i.1 < A.card then (eA ⟨i.1, h⟩).1 else (eB ⟨i.1 - A.card, by omega⟩).1
  refine ⟨xs, ?_, ?_, ?_, ?_⟩
  · intro i j heq
    by_cases hi : i.1 < A.card <;> by_cases hj : j.1 < A.card
    · simp only [xs, dif_pos hi, dif_pos hj] at heq
      have h1 := eA.injective (Subtype.ext heq)
      exact Fin.ext (congrArg (fun z : Fin A.card => z.1) h1)
    · simp only [xs, dif_pos hi, dif_neg hj] at heq
      exact absurd (heq ▸ (eA ⟨i.1, hi⟩).2) (Finset.disjoint_right.mp hdisj (eB ⟨j.1 - A.card, by omega⟩).2)
    · simp only [xs, dif_neg hi, dif_pos hj] at heq
      exact absurd (heq ▸ (eB ⟨i.1 - A.card, by omega⟩).2) (Finset.disjoint_left.mp hdisj (eA ⟨j.1, hj⟩).2)
    · simp only [xs, dif_neg hi, dif_neg hj] at heq
      have h1 := eB.injective (Subtype.ext heq)
      have h2 := congrArg (fun z : Fin B.card => z.1) h1
      dsimp only at h2; exact Fin.ext (by omega)
  · intro x; constructor
    · intro hx
      rcases mem_union.mp hx with hA | hB
      · let j := eA.symm ⟨x, hA⟩
        refine ⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩, ?_⟩
        simp only [xs, dif_pos j.2]
        exact congrArg Subtype.val (eA.apply_symm_apply ⟨x, hA⟩)
      · let j := eB.symm ⟨x, hB⟩
        refine ⟨⟨A.card + j.1, Nat.add_lt_add_left j.2 A.card⟩, ?_⟩
        have hnot : ¬ (A.card + j.1 < A.card) := by omega
        simp only [xs, dif_neg hnot]
        have hsub : (⟨A.card + j.1 - A.card, by have := j.2; omega⟩ : Fin B.card) = j := Fin.ext (by dsimp only; omega)
        rw [hsub]; exact congrArg Subtype.val (eB.apply_symm_apply ⟨x, hB⟩)
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 < A.card
      · simp only [xs, dif_pos hi]; exact mem_union_left _ (eA ⟨i.1, hi⟩).2
      · simp only [xs, dif_neg hi]; exact mem_union_right _ (eB ⟨i.1 - A.card, by omega⟩).2
  · intro i; constructor
    · intro hA
      by_contra hnot
      simp only [xs, dif_neg hnot] at hA
      exact Finset.disjoint_left.mp hdisj hA (eB ⟨i.1 - A.card, by omega⟩).2
    · intro hi; simp only [xs, dif_pos hi]; exact (eA ⟨i.1, hi⟩).2
  · intro i; constructor
    · intro hB
      by_contra hlt
      have hi : i.1 < A.card := by omega
      simp only [xs, dif_pos hi] at hB
      exact Finset.disjoint_left.mp hdisj (eA ⟨i.1, hi⟩).2 hB
    · intro hge
      have hnot : ¬ i.1 < A.card := by omega
      simp only [xs, dif_neg hnot]; exact (eB ⟨i.1 - A.card, by omega⟩).2

lemma close_of_P_empty (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    {k : ℕ} (hk9 : k ≤ 9)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hPe : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1) = ∅)
    (hno_over : ∀ N : Fin k → Finset Block13,
      let L2 := L.filter fun e => e.card = 2
      let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
      let rem := fun (F : Fin k → Finset Block13) (v : Fin 13) =>
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
      let Phi := fun (F : Fin k → Finset Block13) => ∑ v : Fin 13, (rem F v - (13 - k))
      let Valid := fun (F : Fin k → Finset Block13) =>
        (∀ c, F c ⊆ L2) ∧
        (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
        (∀ v ∈ P, rem F v ≤ rem (fun _ => ∅) v)
      Valid N →
      (∀ N', Valid N' → 100 * Phi N + (78 - (Finset.univ.biUnion N).card) ≤
        100 * Phi N' + (78 - (Finset.univ.biUnion N').card)) →
      ∀ u : Fin 13, u ∉ P → rem N u ≤ 13 - k) : False := by
  let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
  exact extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (fun _ => ∅)
    (fun _ => empty_subset _)
    (fun _ _ h => absurd h (notMem_empty _))
    (fun _ _ h => absurd h (notMem_empty _))
    (fun _ _ _ => disjoint_empty_left _)
    P ⟨0, by omega⟩
    (fun v hv => by dsimp only [P] at hv; rw [hPe] at hv; exact absurd hv (notMem_empty _))
    (fun v hv _ => by dsimp only [P] at hv; rw [hPe] at hv; exact absurd hv (notMem_empty _))
    (fun u hu w hw _ => by
      have hdu : 2 ≤ (L.filter fun b => b.card = 4 ∧ u ∈ b).card := by
        by_contra hlt; exact hu (mem_filter.mpr ⟨mem_univ u, by omega⟩)
      have hdw : 2 ≤ (L.filter fun b => b.card = 4 ∧ w ∈ b).card := by
        by_contra hlt; exact hw (mem_filter.mpr ⟨mem_univ w, by omega⟩)
      omega)
    hno_over

lemma close_of_precover_P (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    {k m : ℕ} (hk9 : k ≤ 9) (hm : 0 < m)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (xs : Fin m → Fin 13)
    (hxs_cov : ∀ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1 → ∃ i : Fin m, xs i = v)
    (N0 : Fin k → Finset Block13)
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ b, ∀ e ∈ N0 (c3 b), Disjoint b.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (hcov_star : (L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - k) ≤
      ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ Finset.univ.biUnion N0).card)
    (hcov_rest : ∀ i : Fin m, i ≠ ⟨0, hm⟩ →
      (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - k) ≤
      ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ Finset.univ.biUnion N0).card)
    (hno_over : ∀ N : Fin k → Finset Block13,
      let L2 := L.filter fun e => e.card = 2
      let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
      let rem := fun (F : Fin k → Finset Block13) (v : Fin 13) =>
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
      let Phi := fun (F : Fin k → Finset Block13) => ∑ v : Fin 13, (rem F v - (13 - k))
      let Valid := fun (F : Fin k → Finset Block13) =>
        (∀ c, F c ⊆ L2) ∧
        (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
        (∀ v ∈ P, rem F v ≤ rem N0 v)
      Valid N →
      (∀ N', Valid N' → 100 * Phi N + (78 - (Finset.univ.biUnion N).card) ≤
        100 * Phi N' + (78 - (Finset.univ.biUnion N').card)) →
      ∀ u : Fin 13, u ∉ P → rem N u ≤ 13 - k) : False := by
  let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
  refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 N0
    hN0_sub hN0_match hN0_disjB hN0_pdisj P (xs ⟨0, hm⟩) ?_ ?_ ?_ hno_over
  · intro v hv
    obtain ⟨i, rfl⟩ := hxs_cov v (mem_filter.mp hv).2
    have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ xs i ∈ e) (Finset.univ.biUnion N0)
    by_cases hi : i = ⟨0, hm⟩
    · subst hi; omega
    · have := hcov_rest i hi; omega
  · intro v hv hne
    obtain ⟨i, rfl⟩ := hxs_cov v (mem_filter.mp hv).2
    have hi : i ≠ ⟨0, hm⟩ := fun h => hne (congrArg xs h)
    have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ xs i ∈ e) (Finset.univ.biUnion N0)
    have := hcov_rest i hi; omega
  · intro u hu w hw _
    have hdu : 2 ≤ (L.filter fun b => b.card = 4 ∧ u ∈ b).card := by
      by_contra hlt; exact hu (mem_filter.mpr ⟨mem_univ u, by omega⟩)
    have hdw : 2 ≤ (L.filter fun b => b.card = 4 ∧ w ∈ b).card := by
      by_contra hlt; exact hw (mem_filter.mpr ⟨mem_univ w, by omega⟩)
    omega

lemma no_over_of_k_le_7 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {k : ℕ} (hk7 : k ≤ 7) (N : Fin k → Finset Block13) :
    ∀ u : Fin 13,
      u ∉ Finset.univ.filter (fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1) →
      ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 13 - k := by
  intro u hu
  have hdu : 2 ≤ (L.filter fun b => b.card = 4 ∧ u ∈ b).card := by
    by_contra hlt; exact hu (mem_filter.mpr ⟨mem_univ u, by omega⟩)
  have h12 := deg_eq_12_gen L hsize hlin hcov hb4 u
  have hle : ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤
      (L.filter fun e => e.card = 2 ∧ u ∈ e).card := card_le_card sdiff_subset
  omega

lemma exists_explicit_precover (L : Finset Block13)
    {k m : ℕ}
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (ord : Fin k ≃ Fin k)
    (xs : Fin m → Fin 13) (hxs_inj : Function.Injective xs)
    (need_i : Fin m → ℕ)
    (A_idx : Fin k → Finset (Fin m))
    (forbid : Fin m → Finset (Fin k))
    (io : Fin k → Fin m → ℕ)
    (hforb_ok : ∀ t : Fin k, ∀ i ∈ A_idx t, ∀ b, c3 b = ord t → xs i ∉ b.1)
    (havoid_sub : ∀ t : Fin k, ∀ i : Fin m, (∀ b, c3 b = ord t → xs i ∉ b.1) → t ∉ forbid i)
    (hcnt_ok : ∀ i : Fin m, need_i i ≤ (Finset.univ.filter fun t : Fin k => i ∈ A_idx t).card)
    (hio_def : ∀ t : Fin k, ∀ i ∈ A_idx t,
      io t i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
        ∀ b, c3 b = ord t → Disjoint e b.1).card)
    (hcap_ok : ∀ t : Fin k, ∀ i ∈ A_idx t,
      (A_idx t).card + min (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1) ≤ io t i) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ b, ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ i : Fin m, need_i i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let need : Fin 13 → ℕ := fun v => if h : ∃ i : Fin m, xs i = v then need_i h.choose else 0
  let A : Fin k → Finset (Fin 13) := fun t => (A_idx t).image xs
  have hneed_xs : ∀ i : Fin m, need (xs i) = need_i i := fun i => by
    have hex : ∃ j : Fin m, xs j = xs i := ⟨i, rfl⟩
    simp only [need, dif_pos hex]; congr 1; exact hxs_inj hex.choose_spec
  have hforb' : ∀ t : Fin k, ∀ v ∈ A t, ∀ b, c3 b = ord t → v ∉ b.1 := by
    intro t v hv b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact hforb_ok t i hi b hb
  have hneed' : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin k => v ∈ A t).card := by
    intro v
    by_cases hex : ∃ i : Fin m, xs i = v
    · obtain ⟨i, rfl⟩ := hex
      rw [hneed_xs i]
      refine (hcnt_ok i).trans (card_le_card fun t ht => ?_)
      exact mem_filter.mpr ⟨mem_univ t, mem_image.mpr ⟨i, (mem_filter.mp ht).2, rfl⟩⟩
    · simp only [need, dif_neg hex]; exact Nat.zero_le _
  have hcap' : ∀ t : Fin k, ∀ v ∈ A t,
      (A t).card + min (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧
        ∀ b, c3 b = ord t' → v ∉ b.1).card (need v - 1) ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e =>
        ∀ b, c3 b = ord t → Disjoint e b.1).card := by
    intro t v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    rw [Finset.card_image_of_injective _ hxs_inj, hneed_xs i]
    have h1 := hcap_ok t i hi
    have h2 := hio_def t i hi
    have hsub : (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧ ∀ b, c3 b = ord t' → xs i ∉ b.1) ⊆
        (Finset.univ.filter fun t' : Fin k => t'.1 < t.1 ∧ t' ∉ forbid i) := by
      intro t' ht'
      obtain ⟨_, hlt, hav⟩ := mem_filter.mp ht'
      exact mem_filter.mpr ⟨mem_univ t', hlt, havoid_sub t' i hav⟩
    have hle := card_le_card hsub
    omega
  obtain ⟨N0, h1, h2, h3, h4, h5⟩ := build_precover_dynamic L c3 ord need A hforb' hneed' hcap'
  exact ⟨N0, h1, h2, h3, h4, fun i => by have := h5 (xs i); rwa [hneed_xs i] at this⟩

lemma magic_w0_w1_bound (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) :
    6 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
    2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card +
    2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card +
    16 * (L.filter fun b => b.card = 4).card =
    78 + ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ∧
    ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤
    (L.filter fun b => b.card = 4).card * ((L.filter fun b => b.card = 4).card - 1) := by
  have hm := magic_L4_identities L hsize hlin hcov hb4
  dsimp only at hm
  obtain ⟨hm1, hm2, hm3, hle⟩ := hm
  have heq : ∀ m : ℕ, (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = m) =
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = m) := fun m => by
    ext v; simp only [mem_filter, mem_univ, true_and]
    have : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) = (L.filter fun b => b.card = 4 ∧ v ∈ b) := by
      ext b; simp [and_assoc]
    rw [this]
  rw [heq 0, heq 1, heq 2, heq 3, heq 4] at hm1
  rw [heq 1, heq 2, heq 3, heq 4] at hm2
  rw [heq 2, heq 3, heq 4] at hm3
  exact ⟨by omega, hle⟩

lemma all_L4_inter_of_c2_eq (L : Finset Block13)
    (hc2 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card =
      (L.filter fun b => b.card = 4).card * ((L.filter fun b => b.card = 4).card - 1)) :
    ∀ a ∈ L.filter fun b => b.card = 4, ∀ b ∈ L.filter fun b => b.card = 4, a ≠ b → (a ∩ b).Nonempty := by
  let L4 := L.filter fun b => b.card = 4
  have hoff : L4.offDiag.card = L4.card * (L4.card - 1) := by
    rw [Finset.offDiag_card]
    rcases L4.card with _ | m
    · simp
    · rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
  have hsub : (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) = L4.offDiag :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hc2, hoff])
  intro a ha b hb hne
  have hmem : (a, b) ∈ L4.offDiag := mem_offDiag.mpr ⟨ha, hb, hne⟩
  rw [← hsub] at hmem
  exact (mem_filter.mp hmem).2

lemma b3_hits_all_7_P_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 7)
    (b3 : Block13) (hb3 : b3 ∈ L.filter fun b => b.card = 3)
    (hhits : ∀ a ∈ L.filter fun b => b.card = 4, (a ∩ b3).Nonempty) :
    (∀ v ∈ b3, 1 ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card) ∧
    (b3.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 1 := by
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  have hd4_eq : ∀ v, d4 v = (L4.filter fun a => v ∈ a).card := fun v => by
    have : (L.filter fun b => b.card = 4 ∧ v ∈ b) = L4.filter fun a => v ∈ a := by
      ext a; simp [L4, and_assoc]
    exact congrArg card this
  have hsum : ∑ v ∈ b3, d4 v = 7 := by
    have hdisj : (b3 : Set (Fin 13)).PairwiseDisjoint (fun v => L4.filter fun a => v ∈ a) := by
      intro x hx y hy hxy
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro a hax hay
      have haL : a ∈ L := (mem_filter.mp (mem_filter.mp hax).1).1
      have ha4 : a.card = 4 := (mem_filter.mp (mem_filter.mp hax).1).2
      have hne : a ≠ b3 := fun h => by rw [h, (mem_filter.mp hb3).2] at ha4; omega
      have h2 : 2 ≤ (a ∩ b3).card := by
        have hsub : ({x, y} : Block13) ⊆ a ∩ b3 := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨(mem_filter.mp hax).2, hx⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hay).2, hy⟩
        exact (by rw [card_pair hxy] : 2 ≤ ({x, y} : Block13).card).trans (card_le_card hsub)
      have h1 := hlin a haL b3 (mem_filter.mp hb3).1 hne
      omega
    have hunion : b3.biUnion (fun v => L4.filter fun a => v ∈ a) = L4 := by
      ext a; rw [mem_biUnion]; constructor
      · rintro ⟨_, _, ha⟩; exact (mem_filter.mp ha).1
      · intro ha; obtain ⟨v, hv⟩ := hhits a ha
        exact ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨ha, (mem_inter.mp hv).1⟩⟩
    have hc := card_biUnion hdisj
    rw [hunion] at hc
    have hL4c : L4.card = 7 := hn4
    rw [hL4c] at hc
    exact (sum_congr rfl fun v _ => hd4_eq v).trans hc.symm
  have hle3 : ∀ v ∈ b3, d4 v ≤ 3 := fun v hv => by
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    change _ + 3 * d4 v + _ = 12 at h12
    have h3pos : 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card :=
      Finset.card_pos.mpr ⟨b3, mem_filter.mpr ⟨(mem_filter.mp hb3).1, (mem_filter.mp hb3).2, hv⟩⟩
    omega
  constructor
  · intro v hv
    change 1 ≤ d4 v
    by_contra h0
    have hdv0 : d4 v = 0 := by omega
    have h1 := add_sum_erase b3 d4 hv
    have h2 : ∑ x ∈ b3.erase v, d4 x ≤ ∑ _x ∈ b3.erase v, 3 := sum_le_sum fun x hx => hle3 x (mem_erase.mp hx).2
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, (mem_filter.mp hb3).2] at h2
    omega
  · change (b3.filter fun v => d4 v = 1).card ≤ 1
    by_contra hgt1
    have h2 : 2 ≤ (b3.filter fun v => d4 v = 1).card := by omega
    obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hSc
    have hx := mem_filter.mp (hSsub (mem_insert_self x {y}))
    have hy := mem_filter.mp (hSsub (mem_insert_of_mem (mem_singleton_self y)))
    have hrest : ((b3.erase x).erase y).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy.1⟩), card_erase_of_mem hx.1, (mem_filter.mp hb3).2]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrest
    have hzb3 : z ∈ b3 := (mem_erase.mp (mem_erase.mp (hz_eq ▸ mem_singleton_self z)).2).2
    have hdz := hle3 z hzb3
    have h1 := add_sum_erase b3 d4 hx.1
    have h2' := add_sum_erase (b3.erase x) d4 (mem_erase.mpr ⟨hxy.symm, hy.1⟩)
    rw [hz_eq, sum_singleton] at h2'
    omega

/- ## Case 1: `n_4 = 8, n_3 = 0` (`k = 8`) -/

set_option maxHeartbeats 800000 in
lemma close_n4_eq_8_n3_0 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    (hL3_8 : (L.filter fun b => 3 ≤ b.card).card = 8) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  have hL4_eq_L3 : L4 = L3 := eq_of_subset_of_card_le
    (fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩)
    (by dsimp only [L4, L3]; omega)
  have hd3_zero : ∀ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0 := fun v => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨hbL, hb3, _⟩ := mem_filter.mp hb
    have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hbL, by omega⟩
    rw [← hL4_eq_L3] at hbL3
    have := (mem_filter.mp hbL3).2; omega
  let eL3 : ↑L3 ≃ Fin 8 := L3.equivFinOfCardEq hL3_8
  let c3 : ↑L3 → Fin 8 := eL3
  have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hne _ h => hne (eL3.injective h)
  have hno_over_fn : ∀ N0 N : Fin 8 → Finset Block13,
      let L2 := L.filter fun e => e.card = 2
      let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
      let rem := fun (F : Fin 8 → Finset Block13) (v : Fin 13) =>
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
      let Phi := fun (F : Fin 8 → Finset Block13) => ∑ v : Fin 13, (rem F v - (13 - 8))
      let Valid := fun (F : Fin 8 → Finset Block13) =>
        (∀ c, F c ⊆ L2) ∧
        (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A : ↑L3, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
        (∀ v ∈ P, rem F v ≤ rem N0 v)
      Valid N →
      (∀ N', Valid N' → 100 * Phi N + (78 - (Finset.univ.biUnion N).card) ≤
        100 * Phi N' + (78 - (Finset.univ.biUnion N').card)) →
      ∀ u : Fin 13, u ∉ P → rem N u ≤ 13 - 8 := by
    intro N0 N
    dsimp only
    intro hVN hNmin
    refine no_over_n4_eq_8 L hsize hlin hcov hb4 hn4 (by omega) (by omega) c3 hc3 N0 N hVN hNmin ?_
    intro u
    dsimp only
    intro hd4u hd3u hremu hmax
    have hnbr_pos : 0 < (Finset.univ.filter fun w : Fin 13 =>
        ({u, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).card := by
      have hob := overload_bounds L hsize hlin hcov hb4 (by omega) c3 hc3 N0 N
        (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1) hVN hNmin hremu
      dsimp only at hob; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hnbr_pos
    refine ⟨w, hw, ?_⟩
    have hm := hmax w hw
    have h3w := hd3_zero w
    omega
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hP_eq : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq, hmag_le⟩ := hmag
  rw [hn4] at hmag_eq hmag_le
  change 6 * W0.card + 2 * W1.card + _ + 16 * 8 = 78 + _ at hmag_eq
  have hmag_b : 3 * W0.card + W1.card ≤ 3 := by omega
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe) (hno_over_fn (fun _ => ∅))
  · obtain ⟨xs, hxs_inj, hxs_ran, hxs_W0, hxs_W1⟩ := enum_partition_2 W0 W1 hdisjW
    have hm_pos : 0 < W0.card + W1.card := by
      rw [← card_union_of_disjoint hdisjW, ← hP_eq]; omega
    let need_mid : Fin (W0.card + W1.card) → ℕ := fun i =>
      if i.1 = 0 then (if i.1 < W0.card then 7 else 4) else 5
    let forbid_mid : Fin (W0.card + W1.card) → Finset (Fin 8) := fun i =>
      Finset.univ.filter fun j : Fin 8 => xs i ∈ (eL3.symm j).1
    let io_mid : Fin (W0.card + W1.card) → ℕ := fun i =>
      if i.1 < W0.card then 8 else if W1.card = 3 then 6 else 5
    have hforb_card : ∀ i, (forbid_mid i).card = d4 (xs i) := fun i => by
      refine Finset.card_bij (fun j _ => (eL3.symm j).1) (fun j hj => ?_) (fun a _ b _ h => eL3.symm.injective (Subtype.ext h)) (fun b hb => ?_)
      · have hmem : (eL3.symm j).1 ∈ L4 := by rw [hL4_eq_L3]; exact (eL3.symm j).2
        exact mem_filter.mpr ⟨(mem_filter.mp hmem).1, (mem_filter.mp hmem).2, (mem_filter.mp hj).2⟩
      · obtain ⟨hbL, hb4c, hxb⟩ := mem_filter.mp hb
        have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hbL, by omega⟩
        refine ⟨eL3 ⟨b, hbL3⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa [Equiv.symm_apply_apply] using hxb
        · simp [Equiv.symm_apply_apply]
    have hforb_sum : ∑ i : Fin (W0.card + W1.card), (forbid_mid i).card = W1.card := by
      have h1 : ∀ i, (forbid_mid i).card = if i.1 < W0.card then 0 else 1 := fun i => by
        rw [hforb_card i]
        by_cases h : i.1 < W0.card
        · rw [if_pos h]; exact (mem_filter.mp ((hxs_W0 i).mpr h)).2
        · rw [if_neg h]; exact (mem_filter.mp ((hxs_W1 i).mpr (by omega))).2
      simp_rw [h1]
      rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]
      refine (Finset.card_bij (t := Finset.range W1.card) (fun i _ => i.1 - W0.card) (fun i hi => Finset.mem_range.mpr (by have := (mem_filter.mp hi).2; have := i.2; omega))
        (fun a ha b hb h => Fin.ext (by have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega))
        (fun n hn => ⟨⟨W0.card + n, by have := Finset.mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)).trans (card_range _)
    have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 8 := fun i => by
      rw [hforb_card i]
      by_cases h : i.1 < W0.card
      · have h0 : d4 (xs i) = 0 := (mem_filter.mp ((hxs_W0 i).mpr h)).2
        simp only [need_mid, if_pos h]; split_ifs <;> omega
      · have h1 : d4 (xs i) = 1 := (mem_filter.mp ((hxs_W1 i).mpr (by omega))).2
        simp only [need_mid, if_neg h]; split_ifs <;> omega
    have hio_mid : ∀ j : Fin 8, ∀ i, j ∉ forbid_mid i →
        io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
          ∀ b, c3 b = (Equiv.refl (Fin 8)) (embMid (show 0 + 8 + 0 ≤ 8 by omega) j) → Disjoint e b.1).card := by
      intro j i hnf
      have hnot : xs i ∉ (eL3.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
      change _ + 3 * d4 (xs i) + _ = 12 at h12
      have h3i := hd3_zero (xs i)
      have hjb4 : (eL3.symm j).1.card = 4 := by
        have hmem : (eL3.symm j).1 ∈ L4 := by rw [hL4_eq_L3]; exact (eL3.symm j).2
        exact (mem_filter.mp hmem).2
      have h1blk : ∀ b : ↑L3, c3 b = j → b.1 = (eL3.symm j).1 := fun b hb => by
        have : b = eL3.symm j := by rw [← hb]; exact (eL3.symm_apply_apply b).symm
        exact congrArg Subtype.val this
      have hemb : (Equiv.refl (Fin 8)) (embMid (show 0 + 8 + 0 ≤ 8 by omega) j) = j := Fin.ext (by simp [embMid])
      rw [hemb]
      by_cases h : i.1 < W0.card
      · simp only [io_mid, if_pos h]
        have h0 : d4 (xs i) = 0 := (mem_filter.mp ((hxs_W0 i).mpr h)).2
        have hav := avail_L2_ge_1blk L hlin c3 (xs i) j (eL3.symm j).1 h1blk hnot
        exact le_trans (by omega) hav
      · have h1 : d4 (xs i) = 1 := (mem_filter.mp ((hxs_W1 i).mpr (by omega))).2
        by_cases hw3 : W1.card = 3
        · simp only [io_mid, if_neg h, if_pos hw3]
          have hc2_56 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 8 * (8 - 1) := by omega
          have hall := all_L4_inter_of_c2_eq L (by rw [hn4]; exact hc2_56)
          obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 (xs i); omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
          obtain ⟨hBL, hB4, hxiB⟩ := mem_filter.mp hB
          have hne : (eL3.symm j).1 ≠ B := fun heq => hnot (heq ▸ hxiB)
          have hmemj : (eL3.symm j).1 ∈ L4 := by rw [hL4_eq_L3]; exact (eL3.symm j).2
          have hint := hall _ hmemj B (mem_filter.mpr ⟨hBL, hB4⟩) hne
          have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) j (eL3.symm j).1 B h1blk hnot hBL (by omega) hxiB hint
          exact le_trans (by omega) hav
        · simp only [io_mid, if_neg h, if_neg hw3]
          have hav := avail_L2_ge_1blk L hlin c3 (xs i) j (eL3.symm j).1 h1blk hnot
          exact le_trans (by omega) hav
    have hsum_need : ∑ i : Fin (W0.card + W1.card), need_mid i =
        (if W0.card = 1 then 7 else 4) + 5 * (W0.card + W1.card - 1) := by
      let i0 : Fin (W0.card + W1.card) := ⟨0, hm_pos⟩
      have hsp := add_sum_erase Finset.univ need_mid (mem_univ i0)
      have hrest : ∑ i ∈ Finset.univ.erase i0, need_mid i = 5 * (W0.card + W1.card - 1) := by
        have h5 : ∀ i ∈ Finset.univ.erase i0, need_mid i = 5 := fun i hi => by
          have hne : i.1 ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
          simp [need_mid, hne]
        rw [sum_congr rfl h5, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
        ring
      have h0 : need_mid i0 = if W0.card = 1 then 7 else 4 := by
        by_cases hw0 : W0.card = 1
        · simp [need_mid, i0, hw0]
        · have hw0_0 : W0.card = 0 := by omega
          simp [need_mid, i0, hw0_0]
      omega
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
      precover_from_parts L (f := 0) (d := 8) (l := 0) (by omega) (by omega)
        c3 (Equiv.refl (Fin 8)) xs hxs_inj (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
        need_mid forbid_mid hfeas
        (fun t => Fin.elim0 t)
        (fun j i hnf b hb => by
          have hemb : (Equiv.refl (Fin 8)) (embMid (show 0 + 8 + 0 ≤ 8 by omega) j) = j := Fin.ext (by simp [embMid])
          rw [hemb] at hb
          have hb_eq : b = eL3.symm j := by rw [← hb]; exact (eL3.symm_apply_apply b).symm
          rw [hb_eq]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
        (fun t => Fin.elim0 t)
        (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
        io_mid hio_mid (fun _ => ∅) (fun _ u => Fin.elim0 u)
        (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero]
          rw [hsum_need] at hdM
          rw [hforb_sum] at hDF
          simp only [need_mid, io_mid]
          have hi2 : i.1 < W0.card + W1.card := i.2
          split_ifs at hdM ⊢ <;> omega)
    refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
      (fun v hv => (hxs_ran v).mp (by rw [← hP_eq]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
      N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
    · have hc := hN0_cov ⟨0, hm_pos⟩
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
      change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + _ = 12 at h12
      have h3z := hd3_zero (xs ⟨0, hm_pos⟩)
      by_cases h : 0 < W0.card
      · have h0 : d4 (xs ⟨0, hm_pos⟩) = 0 := (mem_filter.mp ((hxs_W0 ⟨0, hm_pos⟩).mpr h)).2
        simp only [need_mid, if_pos rfl, if_pos h] at hc; omega
      · have h1 : d4 (xs ⟨0, hm_pos⟩) = 1 := (mem_filter.mp ((hxs_W1 ⟨0, hm_pos⟩).mpr (by omega))).2
        simp only [need_mid, if_pos rfl, if_neg h] at hc; omega
    · intro i hi
      have hc := hN0_cov i
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
      change _ + 3 * d4 (xs i) + _ = 12 at h12
      have h3z := hd3_zero (xs i)
      have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      have hnotw0 : ¬ i.1 < W0.card := by omega
      have h1 : d4 (xs i) = 1 := (mem_filter.mp ((hxs_W1 i).mpr (by omega))).2
      simp only [need_mid, if_neg hi0] at hc; omega

/- ## Case 2: `n_4 = 7, n_3 = 0` (`k = 7`, ZERO swaps!) -/

set_option maxHeartbeats 800000 in
lemma close_n4_eq_7_n3_0 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 7)
    (hL3_7 : (L.filter fun b => 3 ≤ b.card).card = 7) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  have hL4_eq_L3 : L4 = L3 := eq_of_subset_of_card_le
    (fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩)
    (by dsimp only [L4, L3]; omega)
  have hd3_zero : ∀ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0 := fun v => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨hbL, hb3, _⟩ := mem_filter.mp hb
    have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hbL, by omega⟩
    rw [← hL4_eq_L3] at hbL3
    have := (mem_filter.mp hbL3).2; omega
  let eL3 : ↑L3 ≃ Fin 7 := L3.equivFinOfCardEq hL3_7
  let c3 : ↑L3 → Fin 7 := eL3
  have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hne _ h => hne (eL3.injective h)
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hP_eq : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq, hmag_le⟩ := hmag
  rw [hn4] at hmag_eq hmag_le
  change 6 * W0.card + 2 * W1.card + _ + 16 * 7 = 78 + _ at hmag_eq
  have hmag_b : 3 * W0.card + W1.card ≤ 4 := by omega
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
      (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
  · obtain ⟨xs, hxs_inj, hxs_ran, hxs_W0, hxs_W1⟩ := enum_partition_2 W0 W1 hdisjW
    have hm_pos : 0 < W0.card + W1.card := by
      rw [← card_union_of_disjoint hdisjW, ← hP_eq]; omega
    let need_mid : Fin (W0.card + W1.card) → ℕ := fun i =>
      if i.1 = 0 then (if i.1 < W0.card then 6 else 3) else 4
    let forbid_mid : Fin (W0.card + W1.card) → Finset (Fin 7) := fun i =>
      Finset.univ.filter fun j : Fin 7 => xs i ∈ (eL3.symm j).1
    let io_mid : Fin (W0.card + W1.card) → ℕ := fun i =>
      if i.1 < W0.card then 8 else if 3 * W0.card + W1.card = 4 then 6 else 5
    have hforb_card : ∀ i, (forbid_mid i).card = d4 (xs i) := fun i => by
      refine Finset.card_bij (fun j _ => (eL3.symm j).1) (fun j hj => ?_) (fun a _ b _ h => eL3.symm.injective (Subtype.ext h)) (fun b hb => ?_)
      · have hmem : (eL3.symm j).1 ∈ L4 := by rw [hL4_eq_L3]; exact (eL3.symm j).2
        exact mem_filter.mpr ⟨(mem_filter.mp hmem).1, (mem_filter.mp hmem).2, (mem_filter.mp hj).2⟩
      · obtain ⟨hbL, hb4c, hxb⟩ := mem_filter.mp hb
        have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hbL, by omega⟩
        refine ⟨eL3 ⟨b, hbL3⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa [Equiv.symm_apply_apply] using hxb
        · simp [Equiv.symm_apply_apply]
    have hforb_sum : ∑ i : Fin (W0.card + W1.card), (forbid_mid i).card = W1.card := by
      have h1 : ∀ i, (forbid_mid i).card = if i.1 < W0.card then 0 else 1 := fun i => by
        rw [hforb_card i]
        by_cases h : i.1 < W0.card
        · rw [if_pos h]; exact (mem_filter.mp ((hxs_W0 i).mpr h)).2
        · rw [if_neg h]; exact (mem_filter.mp ((hxs_W1 i).mpr (by omega))).2
      simp_rw [h1]
      rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]
      refine (Finset.card_bij (t := Finset.range W1.card) (fun i _ => i.1 - W0.card) (fun i hi => Finset.mem_range.mpr (by have := (mem_filter.mp hi).2; have := i.2; omega))
        (fun a ha b hb h => Fin.ext (by have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega))
        (fun n hn => ⟨⟨W0.card + n, by have := Finset.mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)).trans (card_range _)
    have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 7 := fun i => by
      rw [hforb_card i]
      by_cases h : i.1 < W0.card
      · have h0 : d4 (xs i) = 0 := (mem_filter.mp ((hxs_W0 i).mpr h)).2
        simp only [need_mid, if_pos h]; split_ifs <;> omega
      · have h1 : d4 (xs i) = 1 := (mem_filter.mp ((hxs_W1 i).mpr (by omega))).2
        simp only [need_mid, if_neg h]; split_ifs <;> omega
    have hio_mid : ∀ j : Fin 7, ∀ i, j ∉ forbid_mid i →
        io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
          ∀ b, c3 b = (Equiv.refl (Fin 7)) (embMid (show 0 + 7 + 0 ≤ 7 by omega) j) → Disjoint e b.1).card := by
      intro j i hnf
      have hnot : xs i ∉ (eL3.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
      change _ + 3 * d4 (xs i) + _ = 12 at h12
      have h3i := hd3_zero (xs i)
      have hjb4 : (eL3.symm j).1.card = 4 := by
        have hmem : (eL3.symm j).1 ∈ L4 := by rw [hL4_eq_L3]; exact (eL3.symm j).2
        exact (mem_filter.mp hmem).2
      have h1blk : ∀ b : ↑L3, c3 b = j → b.1 = (eL3.symm j).1 := fun b hb => by
        have : b = eL3.symm j := by rw [← hb]; exact (eL3.symm_apply_apply b).symm
        exact congrArg Subtype.val this
      have hemb : (Equiv.refl (Fin 7)) (embMid (show 0 + 7 + 0 ≤ 7 by omega) j) = j := Fin.ext (by simp [embMid])
      rw [hemb]
      by_cases h : i.1 < W0.card
      · simp only [io_mid, if_pos h]
        have h0 : d4 (xs i) = 0 := (mem_filter.mp ((hxs_W0 i).mpr h)).2
        have hav := avail_L2_ge_1blk L hlin c3 (xs i) j (eL3.symm j).1 h1blk hnot
        exact le_trans (by omega) hav
      · have h1 : d4 (xs i) = 1 := (mem_filter.mp ((hxs_W1 i).mpr (by omega))).2
        by_cases htight : 3 * W0.card + W1.card = 4
        · simp only [io_mid, if_neg h, if_pos htight]
          have hc2_42 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 7 * (7 - 1) := by omega
          have hall := all_L4_inter_of_c2_eq L (by rw [hn4]; exact hc2_42)
          obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 (xs i); omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
          obtain ⟨hBL, hB4, hxiB⟩ := mem_filter.mp hB
          have hne : (eL3.symm j).1 ≠ B := fun heq => hnot (heq ▸ hxiB)
          have hmemj : (eL3.symm j).1 ∈ L4 := by rw [hL4_eq_L3]; exact (eL3.symm j).2
          have hint := hall _ hmemj B (mem_filter.mpr ⟨hBL, hB4⟩) hne
          have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) j (eL3.symm j).1 B h1blk hnot hBL (by omega) hxiB hint
          exact le_trans (by omega) hav
        · simp only [io_mid, if_neg h, if_neg htight]
          have hav := avail_L2_ge_1blk L hlin c3 (xs i) j (eL3.symm j).1 h1blk hnot
          exact le_trans (by omega) hav
    have hsum_need : ∑ i : Fin (W0.card + W1.card), need_mid i =
        (if W0.card = 1 then 6 else 3) + 4 * (W0.card + W1.card - 1) := by
      let i0 : Fin (W0.card + W1.card) := ⟨0, hm_pos⟩
      have hsp := add_sum_erase Finset.univ need_mid (mem_univ i0)
      have hrest : ∑ i ∈ Finset.univ.erase i0, need_mid i = 4 * (W0.card + W1.card - 1) := by
        have h4 : ∀ i ∈ Finset.univ.erase i0, need_mid i = 4 := fun i hi => by
          have hne : i.1 ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
          simp [need_mid, hne]
        rw [sum_congr rfl h4, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
        ring
      have h0 : need_mid i0 = if W0.card = 1 then 6 else 3 := by
        by_cases hw0 : W0.card = 1
        · simp [need_mid, i0, hw0]
        · have hw0_0 : W0.card = 0 := by omega
          simp [need_mid, i0, hw0_0]
      omega
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
      precover_from_parts L (f := 0) (d := 7) (l := 0) (by omega) (by omega)
        c3 (Equiv.refl (Fin 7)) xs hxs_inj (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
        need_mid forbid_mid hfeas
        (fun t => Fin.elim0 t)
        (fun j i hnf b hb => by
          have hemb : (Equiv.refl (Fin 7)) (embMid (show 0 + 7 + 0 ≤ 7 by omega) j) = j := Fin.ext (by simp [embMid])
          rw [hemb] at hb
          have hb_eq : b = eL3.symm j := by rw [← hb]; exact (eL3.symm_apply_apply b).symm
          rw [hb_eq]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
        (fun t => Fin.elim0 t)
        (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
        io_mid hio_mid (fun _ => ∅) (fun _ u => Fin.elim0 u)
        (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero]
          rw [hsum_need] at hdM
          rw [hforb_sum] at hDF
          simp only [need_mid, io_mid]
          have hi2 : i.1 < W0.card + W1.card := i.2
          split_ifs at hdM ⊢ <;> omega)
    refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
      (fun v hv => (hxs_ran v).mp (by rw [← hP_eq]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
      N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
      (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
    · have hc := hN0_cov ⟨0, hm_pos⟩
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
      change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + _ = 12 at h12
      have h3z := hd3_zero (xs ⟨0, hm_pos⟩)
      by_cases h : 0 < W0.card
      · have h0 : d4 (xs ⟨0, hm_pos⟩) = 0 := (mem_filter.mp ((hxs_W0 ⟨0, hm_pos⟩).mpr h)).2
        simp only [need_mid, if_pos rfl, if_pos h] at hc; omega
      · have h1 : d4 (xs ⟨0, hm_pos⟩) = 1 := (mem_filter.mp ((hxs_W1 ⟨0, hm_pos⟩).mpr (by omega))).2
        simp only [need_mid, if_pos rfl, if_neg h] at hc; omega
    · intro i hi
      have hc := hN0_cov i
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
      change _ + 3 * d4 (xs i) + _ = 12 at h12
      have h3z := hd3_zero (xs i)
      have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      have hnotw0 : ¬ i.1 < W0.card := by omega
      have h1 : d4 (xs i) = 1 := (mem_filter.mp ((hxs_W1 i).mpr (by omega))).2
      simp only [need_mid, if_neg hi0] at hc; omega

/- ## Case 3: `n_4 = 7, n_3 = 1` (Cases A1 `k=7`, A2 `k=7`, B clique `k=8`) -/

set_option maxHeartbeats 1200000 in
lemma close_n4_eq_7_n3_1 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 7)
    (hL3_8 : (L.filter fun b => 3 ≤ b.card).card = 8) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let L3_only := L.filter fun b => b.card = 3
  have hL3_sp : L3 = L4 ∪ L3_only := by
    ext b; simp only [L3, L4, L3_only, mem_filter, mem_union]; constructor
    · rintro ⟨hbL, h3⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj34 : Disjoint L4 L3_only := by
    rw [Finset.disjoint_left]; intro b h4 h3
    have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hL3o_card : L3_only.card = 1 := by
    have := card_union_of_disjoint hdisj34
    rw [← hL3_sp] at this; dsimp only [L3, L4] at this; omega
  obtain ⟨b3, hb3_eq⟩ := Finset.card_eq_one.mp hL3o_card
  have hb3_mem : b3 ∈ L3_only := hb3_eq ▸ mem_singleton_self b3
  have hb3L : b3 ∈ L := (mem_filter.mp hb3_mem).1
  have hb3_card : b3.card = 3 := (mem_filter.mp hb3_mem).2
  have hd3_eq : ∀ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = if v ∈ b3 then 1 else 0 := fun v => by
    have hfilt : (L.filter fun b => b.card = 3 ∧ v ∈ b) = L3_only.filter fun b => v ∈ b := by
      ext b; simp [L3_only, and_assoc]
    rw [hfilt, hb3_eq]
    by_cases hv : v ∈ b3
    · rw [if_pos hv, filter_singleton, if_pos hv, card_singleton]
    · rw [if_neg hv, filter_singleton, if_neg hv, card_empty]
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hP_eq : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq, hmag_le⟩ := hmag
  rw [hn4] at hmag_eq hmag_le
  change 6 * W0.card + 2 * W1.card + _ + 16 * 7 = 78 + _ at hmag_eq
  have hmag_b : 3 * W0.card + W1.card ≤ 4 := by omega
  by_cases hA1 : ∃ b4s ∈ L4, Disjoint b4s b3
  · -- Case A1: `b3` disjoint from `b4s ∈ L4` => `k = 7`, merge `b4s ∪ b3` into color 6, `d = 6` four-blocks in `0..5`
    obtain ⟨b4s, hb4s, hdisj_s⟩ := hA1
    have hL4r_card : (L4.erase b4s).card = 6 := by rw [card_erase_of_mem hb4s]; exact by dsimp only [L4]; omega
    let eR : ↑(L4.erase b4s) ≃ Fin 6 := (L4.erase b4s).equivFinOfCardEq hL4r_card
    let c3 : ↑L3 → Fin 7 := fun A =>
      if h : A.1 ∈ L4.erase b4s then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
      else ⟨6, by omega⟩
    have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
      intro A B hne hint heq
      by_cases hA : A.1 ∈ L4.erase b4s <;> by_cases hB : B.1 ∈ L4.erase b4s
      · simp only [c3, dif_pos hA, dif_pos hB] at heq
        have h1 : eR ⟨A.1, hA⟩ = eR ⟨B.1, hB⟩ := Fin.ext (congrArg (fun z : Fin 7 => z.1) heq)
        exact hne (Subtype.ext (congrArg (fun z : ↑_ => z.1) (eR.injective h1)))
      · simp only [c3, dif_pos hA, dif_neg hB] at heq
        have := (eR ⟨A.1, hA⟩).2; have h1 := congrArg (fun z : Fin 7 => z.1) heq; dsimp only at h1; omega
      · simp only [c3, dif_neg hA, dif_pos hB] at heq
        have := (eR ⟨B.1, hB⟩).2; have h1 := congrArg (fun z : Fin 7 => z.1) heq; dsimp only at h1; omega
      · have hA2 : A.1 = b4s ∨ A.1 = b3 := by
          have hmem : A.1 ∈ L4 ∪ L3_only := hL3_sp ▸ A.2
          rcases mem_union.mp hmem with h4 | h3
          · left; by_contra hne4; exact hA (mem_erase.mpr ⟨hne4, h4⟩)
          · right; rw [hb3_eq] at h3; exact mem_singleton.mp h3
        have hB2 : B.1 = b4s ∨ B.1 = b3 := by
          have hmem : B.1 ∈ L4 ∪ L3_only := hL3_sp ▸ B.2
          rcases mem_union.mp hmem with h4 | h3
          · left; by_contra hne4; exact hB (mem_erase.mpr ⟨hne4, h4⟩)
          · right; rw [hb3_eq] at h3; exact mem_singleton.mp h3
        rcases hA2 with hA' | hA' <;> rcases hB2 with hB' | hB'
        · exact hne (Subtype.ext (hA'.trans hB'.symm))
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_s (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_s.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · exact hne (Subtype.ext (hA'.trans hB'.symm))
    by_cases hPe : P.card = 0
    · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
        (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
    · let Aset := if W0.Nonempty then W0 else W1 \ b3
      let Bset := P \ Aset
      have hAB_sub : Aset ⊆ P := by
        dsimp only [Aset]; split_ifs
        · rw [hP_eq]; exact subset_union_left
        · rw [hP_eq]; exact sdiff_subset.trans subset_union_right
      have hAB_disj : Disjoint Aset Bset := disjoint_sdiff_self_right
      have hAB_union : Aset ∪ Bset = P := union_sdiff_of_subset hAB_sub
      obtain ⟨xs, hxs_inj, hxs_ran, hxs_A, hxs_B⟩ := enum_partition_2 Aset Bset hAB_disj
      have hm_pos : 0 < Aset.card + Bset.card := by
        rw [← card_union_of_disjoint hAB_disj, hAB_union]; omega
      let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
        let v := xs i
        (if d4 v = 0 then (if v ∈ b3 then 4 else 6)
         else (if v ∈ b3 then 2 else 4)) - (if i.1 = 0 ∧ d4 v = 1 then 1 else 0)
      let forbid_mid : Fin (Aset.card + Bset.card) → Finset (Fin 6) := fun i =>
        Finset.univ.filter fun j : Fin 6 => xs i ∈ (eR.symm j).1
      let io_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
        let v := xs i
        if d4 v = 0 then (if v ∈ b3 then 6 else 8)
        else if v ∈ b3 then (if 3 * W0.card + W1.card = 4 then 4 else 3)
        else (if 3 * W0.card + W1.card = 4 then 6 else 5)
      have hforb_le : ∀ i, (forbid_mid i).card ≤ d4 (xs i) := fun i => by
        refine Finset.card_le_card_of_injOn (fun j : Fin 6 => (eR.symm j).1) (fun j hj => ?_)
          (fun a _ b _ h => eR.symm.injective (Subtype.ext h))
        have hmem := (mem_erase.mp (eR.symm j).2).2
        exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hmem).1, (mem_filter.mp hmem).2, (mem_filter.mp (mem_coe.mp hj)).2⟩)
      have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hAB_union]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
      have hforb_sum : ∑ i : Fin (Aset.card + Bset.card), (forbid_mid i).card ≤ W1.card := by
        calc ∑ i, (forbid_mid i).card ≤ ∑ i, d4 (xs i) := sum_le_sum fun i _ => hforb_le i
          _ = ∑ v ∈ P, d4 v := Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i)
              (fun _ _ _ _ h => hxs_inj h) (fun v hv => by rw [← hAB_union] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩)
              (fun _ _ => rfl)
          _ = W1.card := by
              rw [hP_eq, sum_union hdisjW]
              have h0 : ∑ v ∈ W0, d4 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp hv).2
              have h1 : ∑ v ∈ W1, d4 v = W1.card := by
                rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
              omega
      have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 6 := fun i => by
        have hf := hforb_le i; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
        dsimp only [need_mid]; split_ifs <;> omega
      have h1blk : ∀ j : Fin 6, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1 := by
        intro j b hb
        by_cases hmem : b.1 ∈ L4.erase b4s
        · simp only [c3, dif_pos hmem] at hb
          have h1 : eR ⟨b.1, hmem⟩ = j := Fin.ext (congrArg (fun z : Fin 7 => z.1) hb)
          have h2 : (⟨b.1, hmem⟩ : ↑(L4.erase b4s)) = eR.symm j := by rw [← h1, Equiv.symm_apply_apply]
          exact congrArg Subtype.val h2
        · simp only [c3, dif_neg hmem] at hb
          have := j.2; have h1 := congrArg (fun z : Fin 7 => z.1) hb; dsimp only at h1; omega
      have hio_mid : ∀ j : Fin 6, ∀ i, j ∉ forbid_mid i →
          io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
            ∀ b, c3 b = (Equiv.refl (Fin 7)) (embMid (show 0 + 6 + 0 ≤ 7 by omega) j) → Disjoint e b.1).card := by
        intro j i hnf
        have hemb : (Equiv.refl (Fin 7)) (embMid (show 0 + 6 + 0 ≤ 7 by omega) j) = ⟨j.1, by have := j.2; omega⟩ :=
          Fin.ext (by simp [embMid])
        rw [hemb]
        have hnot : xs i ∉ (eR.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        change _ + 3 * d4 (xs i) + _ = 12 at h12
        have h3i := hd3_eq (xs i)
        have hjb4 : (eR.symm j).1.card = 4 := (mem_filter.mp (mem_erase.mp (eR.symm j).2).2).2
        have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
        dsimp only [io_mid]
        by_cases hd0 : d4 (xs i) = 0
        · simp only [if_pos hd0]
          have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j) hnot
          refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega
        · have hd1 : d4 (xs i) = 1 := by omega
          simp only [if_neg hd0]
          by_cases htight : 3 * W0.card + W1.card = 4
          · have hc2_42 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 7 * (7 - 1) := by omega
            have hall := all_L4_inter_of_c2_eq L (by rw [hn4]; exact hc2_42)
            obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 (xs i); omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
            obtain ⟨hBL, hB4, hxiB⟩ := mem_filter.mp hB
            have hne : (eR.symm j).1 ≠ B := fun heq => hnot (heq ▸ hxiB)
            have hint := hall _ (mem_erase.mp (eR.symm j).2).2 B (mem_filter.mpr ⟨hBL, hB4⟩) hne
            have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 B (h1blk j) hnot hBL (by omega) hxiB hint
            refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega
          · have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j) hnot
            refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega
      let c00 := (W0 \ b3).card
      let c01 := (W0 ∩ b3).card
      let c10 := (W1 \ b3).card
      let c11 := (W1 ∩ b3).card
      have hcW0 : c00 + c01 = W0.card := card_sdiff_add_card_inter W0 b3
      have hcW1 : c10 + c11 = W1.card := card_sdiff_add_card_inter W1 b3
      have hsum_need : ∑ i : Fin (Aset.card + Bset.card), need_mid i =
          6 * c00 + 4 * c01 + 4 * c10 + 2 * c11 - (if W0.card = 0 then 1 else 0) := by
        let fbase : Fin 13 → ℕ := fun v =>
          if d4 v = 0 then (if v ∈ b3 then 4 else 6) else (if v ∈ b3 then 2 else 4)
        have hsum_base : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = 6 * c00 + 4 * c01 + 4 * c10 + 2 * c11 := by
          have hbij : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = ∑ v ∈ P, fbase v :=
            Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
              (fun v hv => by rw [← hAB_union] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩)
              (fun _ _ => rfl)
          rw [hbij, hP_eq, sum_union hdisjW]
          have hW0_sum : ∑ v ∈ W0, fbase v = 6 * c00 + 4 * c01 := by
            rw [← sdiff_union_inter W0 b3, sum_union (disjoint_sdiff_inter W0 b3)]
            have h1 : ∑ v ∈ W0 \ b3, fbase v = 6 * c00 := by
              calc ∑ v ∈ W0 \ b3, fbase v = ∑ _v ∈ W0 \ b3, 6 := sum_congr rfl fun v hv => by
                    have h0 : d4 v = 0 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                    have hn : v ∉ b3 := (mem_sdiff.mp hv).2
                    simp [fbase, h0, hn]
                _ = 6 * c00 := by rw [sum_const, smul_eq_mul]; ring
            have h2 : ∑ v ∈ W0 ∩ b3, fbase v = 4 * c01 := by
              calc ∑ v ∈ W0 ∩ b3, fbase v = ∑ _v ∈ W0 ∩ b3, 4 := sum_congr rfl fun v hv => by
                    have h0 : d4 v = 0 := (mem_filter.mp (mem_inter.mp hv).1).2
                    have hm : v ∈ b3 := (mem_inter.mp hv).2
                    simp [fbase, h0, hm]
                _ = 4 * c01 := by rw [sum_const, smul_eq_mul]; ring
            omega
          have hW1_sum : ∑ v ∈ W1, fbase v = 4 * c10 + 2 * c11 := by
            rw [← sdiff_union_inter W1 b3, sum_union (disjoint_sdiff_inter W1 b3)]
            have h1 : ∑ v ∈ W1 \ b3, fbase v = 4 * c10 := by
              calc ∑ v ∈ W1 \ b3, fbase v = ∑ _v ∈ W1 \ b3, 4 := sum_congr rfl fun v hv => by
                    have h1' : d4 v = 1 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                    have hn : v ∉ b3 := (mem_sdiff.mp hv).2
                    simp [fbase, h1', hn]
                _ = 4 * c10 := by rw [sum_const, smul_eq_mul]; ring
            have h2 : ∑ v ∈ W1 ∩ b3, fbase v = 2 * c11 := by
              calc ∑ v ∈ W1 ∩ b3, fbase v = ∑ _v ∈ W1 ∩ b3, 2 := sum_congr rfl fun v hv => by
                    have h1' : d4 v = 1 := (mem_filter.mp (mem_inter.mp hv).1).2
                    have hm : v ∈ b3 := (mem_inter.mp hv).2
                    simp [fbase, h1', hm]
                _ = 2 * c11 := by rw [sum_const, smul_eq_mul]; ring
            omega
          omega
        let i0 : Fin (Aset.card + Bset.card) := ⟨0, hm_pos⟩
        have hsp1 := add_sum_erase Finset.univ need_mid (mem_univ i0)
        have hsp2 := add_sum_erase Finset.univ (fun i => fbase (xs i)) (mem_univ i0)
        have hrest : ∑ i ∈ Finset.univ.erase i0, need_mid i = ∑ i ∈ Finset.univ.erase i0, fbase (xs i) :=
          sum_congr rfl fun i hi => by
            have hne : i.1 ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
            simp [need_mid, fbase, hne]
        by_cases hw0 : W0.card = 0
        · have hxs0_d1 : d4 (xs i0) = 1 := by
            have hp : d4 (xs i0) ≤ 1 := (mem_filter.mp (hxs_P i0)).2
            by_contra hne1
            have h0 : xs i0 ∈ W0 := mem_filter.mpr ⟨mem_univ _, by omega⟩
            have := Finset.card_pos.mpr ⟨xs i0, h0⟩; omega
          have h0eq : need_mid i0 = fbase (xs i0) - 1 := by simp [need_mid, fbase, i0, hxs0_d1]
          have hfb_pos : 1 ≤ fbase (xs i0) := by dsimp only [fbase]; split_ifs <;> omega
          rw [if_pos hw0]; omega
        · have hW0ne : W0.Nonempty := Finset.card_pos.mp (by omega)
          have hAeq : Aset = W0 := if_pos hW0ne
          have hxs0_d0 : d4 (xs i0) = 0 := by
            have hApos : 0 < Aset.card := by rw [hAeq]; exact Finset.card_pos.mpr hW0ne
            have h0 : xs i0 ∈ Aset := (hxs_A i0).mpr hApos
            rw [hAeq] at h0; exact (mem_filter.mp h0).2
          have h0eq : need_mid i0 = fbase (xs i0) := by simp [need_mid, fbase, i0, hxs0_d0]
          rw [if_neg hw0]; omega
      have hcard_m : Aset.card + Bset.card = W0.card + W1.card := by
        rw [← card_union_of_disjoint hAB_disj, hAB_union, hP_eq, card_union_of_disjoint hdisjW]
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
        precover_from_parts L (f := 0) (d := 6) (l := 0) (by omega) (by omega)
          c3 (Equiv.refl (Fin 7)) xs hxs_inj (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
          need_mid forbid_mid hfeas
          (fun t => Fin.elim0 t)
          (fun j i hnf b hb => by
            have hemb : (Equiv.refl (Fin 7)) (embMid (show 0 + 6 + 0 ≤ 7 by omega) j) = ⟨j.1, by have := j.2; omega⟩ :=
              Fin.ext (by simp [embMid])
            rw [hemb] at hb
            rw [h1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
          (fun t => Fin.elim0 t)
          (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
          io_mid hio_mid (fun _ => ∅) (fun _ u => Fin.elim0 u)
          (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero]
            rw [hsum_need] at hdM
            have hD_le : D ≤ W1.card := hDF.trans hforb_sum
            have hM_le : M ≤ W0.card + W1.card := by omega
            have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            have hc_pos_00 : d4 (xs i) = 0 → xs i ∉ b3 → 1 ≤ c00 := fun h0 hnb =>
              Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h0⟩, hnb⟩⟩
            have hc_pos_01 : d4 (xs i) = 0 → xs i ∈ b3 → 1 ≤ c01 := fun h0 hmb =>
              Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h0⟩, hmb⟩⟩
            have hc_pos_10 : d4 (xs i) = 1 → xs i ∉ b3 → 1 ≤ c10 := fun h1 hnb =>
              Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hnb⟩⟩
            have hc_pos_11 : d4 (xs i) = 1 → xs i ∈ b3 → 1 ≤ c11 := fun h1 hmb =>
              Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hmb⟩⟩
            dsimp only [need_mid, io_mid]
            by_cases hd0 : d4 (xs i) = 0
            · by_cases hmb : xs i ∈ b3
              · have := hc_pos_01 hd0 hmb; simp only [if_pos hd0, if_pos hmb]; split_ifs at hdM ⊢ <;> omega
              · have := hc_pos_00 hd0 hmb; simp only [if_pos hd0, if_neg hmb]; split_ifs at hdM ⊢ <;> omega
            · have hd1 : d4 (xs i) = 1 := by omega
              by_cases hmb : xs i ∈ b3
              · have := hc_pos_11 hd1 hmb; simp only [if_neg hd0, if_pos hmb]; split_ifs at hdM ⊢ <;> omega
              · have := hc_pos_10 hd1 hmb; simp only [if_neg hd0, if_neg hmb]; split_ifs at hdM ⊢ <;> omega)
      refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
        (fun v hv => (hxs_ran v).mp (by rw [hAB_union]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
        (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
      · have hc := hN0_cov ⟨0, hm_pos⟩
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
        change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + _ = 12 at h12
        have h3z := hd3_eq (xs ⟨0, hm_pos⟩)
        have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
        dsimp only [need_mid] at hc; split_ifs at hc h3z <;> omega
      · intro i hi
        have hc := hN0_cov i
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        change _ + 3 * d4 (xs i) + _ = 12 at h12
        have h3z := hd3_eq (xs i)
        have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hnot_d0 : d4 (xs i) ≠ 0 := by
          intro hd0
          have hW0ne : W0.Nonempty := ⟨xs i, mem_filter.mpr ⟨mem_univ _, hd0⟩⟩
          have hAeq : Aset = W0 := if_pos hW0ne
          have hiA : i.1 < Aset.card := (hxs_A i).mp (by rw [hAeq]; exact mem_filter.mpr ⟨mem_univ _, hd0⟩); have hAcard : Aset.card = W0.card := congrArg card hAeq; omega
        dsimp only [need_mid] at hc; split_ifs at hc h3z <;> omega
  · push Not at hA1
    have hhits : ∀ a ∈ L4, (a ∩ b3).Nonempty := fun a ha => by obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hA1 a ha); exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
    have ⟨hb3_d4_ge1, hb3_W1_le1⟩ := b3_hits_all_7_P_bounds L hsize hlin hcov hb4 hn4 b3 hb3_mem hhits
    have hW0_disj_b3 : ∀ v ∈ W0, v ∉ b3 := fun v hv hvb => by
      have h0 : d4 v = 0 := (mem_filter.mp hv).2; have h1 : 1 ≤ d4 v := hb3_d4_ge1 v hvb; omega
    by_cases hA2 : ∃ b4_1 ∈ L4, ∃ b4_2 ∈ L4, Disjoint b4_1 b4_2
    · -- Case A2: `b4_1, b4_2 ∈ L4` disjoint => `k = 7`, merge `b4_1 ∪ b4_2` into color 6, `d = 6` (`5` four-blocks + `b3`) in `0..5`
      obtain ⟨b4_1, hb4_1, b4_2, hb4_2, hdisj12⟩ := hA2
      have hne12 : b4_1 ≠ b4_2 := fun h => by
        rw [h] at hdisj12
        have hne : b4_2.Nonempty := Finset.card_pos.mp (by have := (mem_filter.mp hb4_2).2; omega)
        exact Finset.not_disjoint_iff.mpr (by obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, hx⟩) hdisj12
      have hc2_le40 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 40 := by
        have hoff : L4.offDiag.card = 42 := by rw [Finset.offDiag_card]; dsimp only [L4]; rw [hn4]
        have hsub : (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) ⊆ (L4.offDiag.erase (b4_1, b4_2)).erase (b4_2, b4_1) := by
          intro p hp
          obtain ⟨hp1, hpi⟩ := mem_filter.mp hp
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hp1⟩⟩
          · intro heq; rw [heq] at hpi; obtain ⟨x, hx⟩ := hpi; exact Finset.disjoint_left.mp hdisj12.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
          · intro heq; rw [heq] at hpi; obtain ⟨x, hx⟩ := hpi; exact Finset.disjoint_left.mp hdisj12 (mem_inter.mp hx).1 (mem_inter.mp hx).2
        have hm1 : (b4_1, b4_2) ∈ L4.offDiag := mem_offDiag.mpr ⟨hb4_1, hb4_2, hne12⟩
        have hm2 : (b4_2, b4_1) ∈ L4.offDiag.erase (b4_1, b4_2) :=
          mem_erase.mpr ⟨fun h => hne12 (Prod.mk.inj h).1.symm, mem_offDiag.mpr ⟨hb4_2, hb4_1, hne12.symm⟩⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem hm2, card_erase_of_mem hm1, hoff] at hc; exact hc
      have hmag_b3 : 3 * W0.card + W1.card ≤ 3 := by omega
      let L3rem := (L3.erase b4_1).erase b4_2
      have hb4_1_L3 : b4_1 ∈ L3 := by rw [hL3_sp]; exact mem_union_left _ hb4_1
      have hb4_2_L3 : b4_2 ∈ L3 := by rw [hL3_sp]; exact mem_union_left _ hb4_2
      have hL3rem_card : L3rem.card = 6 := by
        dsimp only [L3rem]
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne12.symm, hb4_2_L3⟩), card_erase_of_mem hb4_1_L3]
        dsimp only [L3]; omega
      let eR : ↑L3rem ≃ Fin 6 := L3rem.equivFinOfCardEq hL3rem_card
      let c3 : ↑L3 → Fin 7 := fun A =>
        if h : A.1 ∈ L3rem then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
        else ⟨6, by omega⟩
      have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
        intro A B hne hint heq
        by_cases hA : A.1 ∈ L3rem <;> by_cases hB : B.1 ∈ L3rem
        · simp only [c3, dif_pos hA, dif_pos hB] at heq
          have h1 : eR ⟨A.1, hA⟩ = eR ⟨B.1, hB⟩ := Fin.ext (congrArg (fun z : Fin 7 => z.1) heq)
          exact hne (Subtype.ext (congrArg (fun z : ↑_ => z.1) (eR.injective h1)))
        · simp only [c3, dif_pos hA, dif_neg hB] at heq
          have := (eR ⟨A.1, hA⟩).2; have h1 := congrArg (fun z : Fin 7 => z.1) heq; dsimp only at h1; omega
        · simp only [c3, dif_neg hA, dif_pos hB] at heq
          have := (eR ⟨B.1, hB⟩).2; have h1 := congrArg (fun z : Fin 7 => z.1) heq; dsimp only at h1; omega
        · have hA2 : A.1 = b4_1 ∨ A.1 = b4_2 := by
            by_contra hnot; push Not at hnot
            exact hA (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, A.2⟩⟩)
          have hB2 : B.1 = b4_1 ∨ B.1 = b4_2 := by
            by_contra hnot; push Not at hnot
            exact hB (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, B.2⟩⟩)
          rcases hA2 with hA' | hA' <;> rcases hB2 with hB' | hB'
          · exact hne (Subtype.ext (hA'.trans hB'.symm))
          · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj12 (mem_inter.mp hx).1 (mem_inter.mp hx).2
          · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj12.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
          · exact hne (Subtype.ext (hA'.trans hB'.symm))
      by_cases hPe : P.card = 0
      · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
          (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
      · let Aset := if W0.Nonempty then W0 else W1 \ b3
        let Bset := P \ Aset
        have hAB_sub : Aset ⊆ P := by
          dsimp only [Aset]; split_ifs
          · rw [hP_eq]; exact subset_union_left
          · rw [hP_eq]; exact sdiff_subset.trans subset_union_right
        have hAB_disj : Disjoint Aset Bset := disjoint_sdiff_self_right
        have hAB_union : Aset ∪ Bset = P := union_sdiff_of_subset hAB_sub
        obtain ⟨xs, hxs_inj, hxs_ran, hxs_A, hxs_B⟩ := enum_partition_2 Aset Bset hAB_disj
        have hm_pos : 0 < Aset.card + Bset.card := by
          rw [← card_union_of_disjoint hAB_disj, hAB_union]; omega
        have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hAB_union]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
        let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
          let v := xs i
          (if d4 v = 0 then 6 else if v ∈ b3 then 2 else 4) - (if i.1 = 0 ∧ d4 v = 1 then 1 else 0)
        let forbid_mid : Fin (Aset.card + Bset.card) → Finset (Fin 6) := fun i =>
          Finset.univ.filter fun j : Fin 6 => xs i ∈ (eR.symm j).1
        let io_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
          let v := xs i
          if d4 v = 0 then 8 else if v ∈ b3 then 3 else 5
        have hforb_le : ∀ i, (forbid_mid i).card ≤ d4 (xs i) + (if xs i ∈ b3 then 1 else 0) := fun i => by
          have hle1 : (forbid_mid i).card ≤ (L3.filter fun b => xs i ∈ b).card := by
            refine Finset.card_le_card_of_injOn (fun j : Fin 6 => (eR.symm j).1) (fun j hj => ?_)
              (fun a _ b _ h => eR.symm.injective (Subtype.ext h))
            have hmem : (eR.symm j).1 ∈ L3 := (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2
            exact mem_coe.mpr (mem_filter.mpr ⟨hmem, (mem_filter.mp (mem_coe.mp hj)).2⟩)
          have hsp : (L3.filter fun b => xs i ∈ b).card = d4 (xs i) + (if xs i ∈ b3 then 1 else 0) := by
            have h1 : (L3.filter fun b => xs i ∈ b) = (L.filter fun b => b.card = 4 ∧ xs i ∈ b) ∪
                (L.filter fun b => b.card = 3 ∧ xs i ∈ b) := by
              ext b; simp only [L3, mem_filter, mem_union]; constructor
              · rintro ⟨⟨hbL, h3⟩, hxb⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hxb⟩; exact Or.inr ⟨hbL, by omega, hxb⟩
              · rintro (⟨hbL, h4, hxb⟩ | ⟨hbL, h3, hxb⟩) <;> exact ⟨⟨hbL, by omega⟩, hxb⟩
            have hd : Disjoint (L.filter fun b => b.card = 4 ∧ xs i ∈ b) (L.filter fun b => b.card = 3 ∧ xs i ∈ b) := by
              rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
            rw [h1, card_union_of_disjoint hd, hd3_eq (xs i)]
          omega
        let c10 := (W1 \ b3).card
        let c11 := (W1 ∩ b3).card
        have hcW1 : c10 + c11 = W1.card := card_sdiff_add_card_inter W1 b3
        have hc11_le1 : c11 ≤ 1 := by
          have hsub : W1 ∩ b3 ⊆ b3.filter fun v => d4 v = 1 := fun v hv =>
            mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩
          exact (card_le_card hsub).trans hb3_W1_le1
        have hforb_sum : ∑ i : Fin (Aset.card + Bset.card), (forbid_mid i).card ≤ W1.card + c11 := by
          calc ∑ i, (forbid_mid i).card ≤ ∑ i, (d4 (xs i) + (if xs i ∈ b3 then 1 else 0)) := sum_le_sum fun i _ => hforb_le i
            _ = ∑ v ∈ P, (d4 v + (if v ∈ b3 then 1 else 0)) :=
                Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
                  (fun v hv => by rw [← hAB_union] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩)
                  (fun _ _ => rfl)
            _ = W1.card + c11 := by
                rw [sum_add_distrib, hP_eq, sum_union hdisjW, sum_union hdisjW]
                have h0 : ∑ v ∈ W0, d4 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp hv).2
                have h1 : ∑ v ∈ W1, d4 v = W1.card := by
                  rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
                have h2 : ∑ v ∈ W0, (if v ∈ b3 then 1 else 0) = 0 :=
                  sum_eq_zero fun v hv => if_neg (hW0_disj_b3 v hv)
                have h3 : ∑ v ∈ W1, (if v ∈ b3 then 1 else 0) = c11 := by
                  rw [sum_boole]; exact congrArg card (by ext v; simp [mem_filter, mem_inter])
                omega
        have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 6 := fun i => by
          have hf := hforb_le i; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
          by_cases hd0 : d4 (xs i) = 0
          · have hnb : xs i ∉ b3 := hW0_disj_b3 (xs i) (mem_filter.mpr ⟨mem_univ _, hd0⟩)
            dsimp only [need_mid]; simp only [if_pos hd0, if_neg hnb] at hf ⊢; split_ifs <;> omega
          · dsimp only [need_mid]; split_ifs at hf ⊢ <;> omega
        have h1blk : ∀ j : Fin 6, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1 := by
          intro j b hb
          by_cases hmem : b.1 ∈ L3rem
          · simp only [c3, dif_pos hmem] at hb
            have h1 : eR ⟨b.1, hmem⟩ = j := Fin.ext (congrArg (fun z : Fin 7 => z.1) hb)
            have h2 : (⟨b.1, hmem⟩ : ↑L3rem) = eR.symm j := by rw [← h1, Equiv.symm_apply_apply]
            exact congrArg Subtype.val h2
          · simp only [c3, dif_neg hmem] at hb
            have := j.2; have h1 := congrArg (fun z : Fin 7 => z.1) hb; dsimp only at h1; omega
        have hio_mid : ∀ j : Fin 6, ∀ i, j ∉ forbid_mid i →
            io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
              ∀ b, c3 b = (Equiv.refl (Fin 7)) (embMid (show 0 + 6 + 0 ≤ 7 by omega) j) → Disjoint e b.1).card := by
          intro j i hnf
          have hemb : (Equiv.refl (Fin 7)) (embMid (show 0 + 6 + 0 ≤ 7 by omega) j) = ⟨j.1, by have := j.2; omega⟩ :=
            Fin.ext (by simp [embMid])
          rw [hemb]
          have hnot : xs i ∉ (eR.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          change _ + 3 * d4 (xs i) + _ = 12 at h12
          have h3i := hd3_eq (xs i)
          have hjb4 : (eR.symm j).1.card ≤ 4 := hb4 _ (mem_filter.mp (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2).1
          have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
          have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j) hnot
          dsimp only [io_mid]
          by_cases hd0 : d4 (xs i) = 0
          · have hnb : xs i ∉ b3 := hW0_disj_b3 (xs i) (mem_filter.mpr ⟨mem_univ _, hd0⟩)
            simp only [if_pos hd0, if_neg hnb] at h3i ⊢; exact le_trans (by omega) hav
          · simp only [if_neg hd0]; refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega
        have hsum_need : ∑ i : Fin (Aset.card + Bset.card), need_mid i =
            6 * W0.card + 4 * c10 + 2 * c11 - (if W0.card = 0 then 1 else 0) := by
          let fbase : Fin 13 → ℕ := fun v => if d4 v = 0 then 6 else if v ∈ b3 then 2 else 4
          have hsum_base : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = 6 * W0.card + 4 * c10 + 2 * c11 := by
            have hbij : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = ∑ v ∈ P, fbase v :=
              Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
                (fun v hv => by rw [← hAB_union] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩)
                (fun _ _ => rfl)
            rw [hbij, hP_eq, sum_union hdisjW]
            have hW0_sum : ∑ v ∈ W0, fbase v = 6 * W0.card := by
              calc ∑ v ∈ W0, fbase v = ∑ _v ∈ W0, 6 := sum_congr rfl fun v hv => by simp [fbase, (mem_filter.mp hv).2]
                _ = 6 * W0.card := by rw [sum_const, smul_eq_mul]; ring
            have hW1_sum : ∑ v ∈ W1, fbase v = 4 * c10 + 2 * c11 := by
              rw [← sdiff_union_inter W1 b3, sum_union (disjoint_sdiff_inter W1 b3)]
              have h1 : ∑ v ∈ W1 \ b3, fbase v = 4 * c10 := by
                calc ∑ v ∈ W1 \ b3, fbase v = ∑ _v ∈ W1 \ b3, 4 := sum_congr rfl fun v hv => by
                      have h1' : d4 v = 1 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                      have hn : v ∉ b3 := (mem_sdiff.mp hv).2
                      simp [fbase, h1', hn]
                  _ = 4 * c10 := by rw [sum_const, smul_eq_mul]; ring
              have h2 : ∑ v ∈ W1 ∩ b3, fbase v = 2 * c11 := by
                calc ∑ v ∈ W1 ∩ b3, fbase v = ∑ _v ∈ W1 ∩ b3, 2 := sum_congr rfl fun v hv => by
                      have h1' : d4 v = 1 := (mem_filter.mp (mem_inter.mp hv).1).2
                      have hm : v ∈ b3 := (mem_inter.mp hv).2
                      simp [fbase, h1', hm]
                  _ = 2 * c11 := by rw [sum_const, smul_eq_mul]; ring
              omega
            omega
          let i0 : Fin (Aset.card + Bset.card) := ⟨0, hm_pos⟩
          have hsp1 := add_sum_erase Finset.univ need_mid (mem_univ i0)
          have hsp2 := add_sum_erase Finset.univ (fun i => fbase (xs i)) (mem_univ i0)
          have hrest : ∑ i ∈ Finset.univ.erase i0, need_mid i = ∑ i ∈ Finset.univ.erase i0, fbase (xs i) :=
            sum_congr rfl fun i hi => by
              have hne : i.1 ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
              simp [need_mid, fbase, hne]
          by_cases hw0 : W0.card = 0
          · have hxs0_d1 : d4 (xs i0) = 1 := by
              have hp : d4 (xs i0) ≤ 1 := (mem_filter.mp (hxs_P i0)).2
              by_contra hne1; have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i0, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩; omega
            have h0eq : need_mid i0 = fbase (xs i0) - 1 := by simp [need_mid, fbase, i0, hxs0_d1]
            have hfb_pos : 1 ≤ fbase (xs i0) := by dsimp only [fbase]; split_ifs <;> omega
            rw [if_pos hw0]; omega
          · have hW0ne : W0.Nonempty := Finset.card_pos.mp (by omega)
            have hAeq : Aset = W0 := if_pos hW0ne
            have hxs0_d0 : d4 (xs i0) = 0 := by
              have hApos : 0 < Aset.card := by rw [hAeq]; exact Finset.card_pos.mpr hW0ne
              have h0 : xs i0 ∈ Aset := (hxs_A i0).mpr hApos
              rw [hAeq] at h0; exact (mem_filter.mp h0).2
            have h0eq : need_mid i0 = fbase (xs i0) := by simp [need_mid, fbase, i0, hxs0_d0]
            rw [if_neg hw0]; omega
        have hcard_m : Aset.card + Bset.card = W0.card + W1.card := by
          rw [← card_union_of_disjoint hAB_disj, hAB_union, hP_eq, card_union_of_disjoint hdisjW]
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          precover_from_parts L (f := 0) (d := 6) (l := 0) (by omega) (by omega)
            c3 (Equiv.refl (Fin 7)) xs hxs_inj (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
            need_mid forbid_mid hfeas
            (fun t => Fin.elim0 t)
            (fun j i hnf b hb => by
              have hemb : (Equiv.refl (Fin 7)) (embMid (show 0 + 6 + 0 ≤ 7 by omega) j) = ⟨j.1, by have := j.2; omega⟩ :=
                Fin.ext (by simp [embMid])
              rw [hemb] at hb; rw [h1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
            (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
            io_mid hio_mid (fun _ => ∅) (fun _ u => Fin.elim0 u)
            (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
              simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero]
              rw [hsum_need] at hdM
              have hD_le : D ≤ W1.card + c11 := hDF.trans hforb_sum
              have hM_le : M ≤ W0.card + W1.card := by omega
              have hD_s1 : s = 1 → D ≤ M := fun h => by rw [h, one_mul] at hDsM; exact hDsM
              have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
              have hc_pos_10 : d4 (xs i) = 1 → xs i ∉ b3 → 1 ≤ c10 := fun h1 hnb =>
                Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hnb⟩⟩
              have hc_pos_11 : d4 (xs i) = 1 → xs i ∈ b3 → 1 ≤ c11 := fun h1 hmb =>
                Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hmb⟩⟩
              dsimp only [need_mid, io_mid]
              by_cases hd0 : d4 (xs i) = 0
              · simp only [if_pos hd0]; split_ifs at hdM ⊢ <;> omega
              · have hd1 : d4 (xs i) = 1 := by omega
                by_cases hmb : xs i ∈ b3
                · have := hc_pos_11 hd1 hmb; simp only [if_neg hd0, if_pos hmb]; split_ifs at hdM ⊢ <;> omega
                · have := hc_pos_10 hd1 hmb; simp only [if_neg hd0, if_neg hmb]; split_ifs at hdM ⊢ <;> omega)
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
          (fun v hv => (hxs_ran v).mp (by rw [hAB_union]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
          (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
        · have hc := hN0_cov ⟨0, hm_pos⟩
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
          change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + _ = 12 at h12
          have h3z := hd3_eq (xs ⟨0, hm_pos⟩)
          have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
          by_cases hd0 : d4 (xs ⟨0, hm_pos⟩) = 0
          · have hnb := hW0_disj_b3 (xs ⟨0, hm_pos⟩) (mem_filter.mpr ⟨mem_univ _, hd0⟩)
            dsimp only [need_mid] at hc; simp only [true_and, if_pos hd0, if_neg hnb] at hc h3z
            split_ifs at hc <;> omega
          · dsimp only [need_mid] at hc; split_ifs at hc h3z <;> omega
        · intro i hi
          have hc := hN0_cov i
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          change _ + 3 * d4 (xs i) + _ = 12 at h12
          have h3z := hd3_eq (xs i)
          have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
          have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          have hnot_d0 : d4 (xs i) ≠ 0 := by
            intro hd0
            have hW0ne : W0.Nonempty := ⟨xs i, mem_filter.mpr ⟨mem_univ _, hd0⟩⟩
            have hAeq : Aset = W0 := if_pos hW0ne
            have hiA : i.1 < Aset.card := (hxs_A i).mp (by rw [hAeq]; exact mem_filter.mpr ⟨mem_univ _, hd0⟩); have hAcard : Aset.card = W0.card := congrArg card hAeq; omega
          dsimp only [need_mid] at hc; split_ifs at hc h3z <;> omega
    · -- Case B (Clique!): all 7 four-blocks pairwise intersect AND b3 hits all 7! `k = 8`, `f = 1` (`b3` at 0), `d = 7` (`L4` at 1..7)
      push Not at hA2
      have hL4_all_inter : ∀ a ∈ L4, ∀ b ∈ L4, a ≠ b → (a ∩ b).Nonempty := fun a ha b hb _ => by
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hA2 a ha b hb)
        exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
      have hc2_42 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42 := by
        have hsub : (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) = L4.offDiag :=
          eq_of_subset_of_card_le (filter_subset _ _) (card_le_card fun p hp => by
            obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp; exact mem_filter.mpr ⟨hp, hL4_all_inter p.1 h1 p.2 h2 hne⟩)
        change (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42
        rw [hsub, Finset.offDiag_card]; dsimp only [L4]; rw [hn4]
      let eL4 : ↑L4 ≃ Fin 7 := L4.equivFinOfCardEq hn4
      let c3 : ↑L3 → Fin 8 := fun A =>
        if h : A.1 ∈ L4 then ⟨1 + (eL4 ⟨A.1, h⟩).1, by have := (eL4 ⟨A.1, h⟩).2; omega⟩
        else ⟨0, by omega⟩
      have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
        intro A B hne _ heq
        by_cases hA : A.1 ∈ L4 <;> by_cases hB : B.1 ∈ L4
        · simp only [c3, dif_pos hA, dif_pos hB] at heq
          have h1 : eL4 ⟨A.1, hA⟩ = eL4 ⟨B.1, hB⟩ := Fin.ext (by have := congrArg (fun z : Fin 8 => z.1) heq; dsimp only at this; omega)
          exact hne (Subtype.ext (congrArg (fun z : ↑_ => z.1) (eL4.injective h1)))
        · simp only [c3, dif_pos hA, dif_neg hB] at heq
          have := congrArg (fun z : Fin 8 => z.1) heq; dsimp only at this; omega
        · simp only [c3, dif_neg hA, dif_pos hB] at heq
          have := congrArg (fun z : Fin 8 => z.1) heq; dsimp only at this; omega
        · have hA3 : A.1 = b3 := by
            have hmem : A.1 ∈ L4 ∪ L3_only := hL3_sp ▸ A.2
            rcases mem_union.mp hmem with h4 | h3
            · exact absurd h4 hA
            · rw [hb3_eq] at h3; exact mem_singleton.mp h3
          have hB3 : B.1 = b3 := by
            have hmem : B.1 ∈ L4 ∪ L3_only := hL3_sp ▸ B.2
            rcases mem_union.mp hmem with h4 | h3
            · exact absurd h4 hB
            · rw [hb3_eq] at h3; exact mem_singleton.mp h3
          exact hne (Subtype.ext (hA3.trans hB3.symm))
      have hno_over_fn : ∀ N0 N : Fin 8 → Finset Block13,
          let L2 := L.filter fun e => e.card = 2
          let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
          let rem := fun (F : Fin 8 → Finset Block13) (v : Fin 13) =>
            ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
          let Phi := fun (F : Fin 8 → Finset Block13) => ∑ v : Fin 13, (rem F v - (13 - 8))
          let Valid := fun (F : Fin 8 → Finset Block13) =>
            (∀ c, F c ⊆ L2) ∧
            (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
            (∀ A : ↑L3, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
            (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
            (∀ v ∈ P, rem F v ≤ rem N0 v)
          Valid N →
          (∀ N', Valid N' → 100 * Phi N + (78 - (Finset.univ.biUnion N).card) ≤
            100 * Phi N' + (78 - (Finset.univ.biUnion N').card)) →
          ∀ u : Fin 13, u ∉ P → rem N u ≤ 13 - 8 := by
        intro N0 N; dsimp only; intro hVN hNmin
        exact no_over_n4_eq_7_clique L hsize hlin hcov hb4 hn4 hL3o_card hb3_mem hhits hc2_42 c3 hc3 N0 N hVN hNmin
      by_cases hPe : P.card = 0
      · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe) (hno_over_fn (fun _ => ∅))
      · let Aset := if W0.Nonempty then W0 else W1 \ b3
        let Bset := P \ Aset
        have hAB_sub : Aset ⊆ P := by
          dsimp only [Aset]; split_ifs
          · rw [hP_eq]; exact subset_union_left
          · rw [hP_eq]; exact sdiff_subset.trans subset_union_right
        have hAB_disj : Disjoint Aset Bset := disjoint_sdiff_self_right
        have hAB_union : Aset ∪ Bset = P := union_sdiff_of_subset hAB_sub
        obtain ⟨xs, hxs_inj, hxs_ran, hxs_A, hxs_B⟩ := enum_partition_2 Aset Bset hAB_disj
        have hm_pos : 0 < Aset.card + Bset.card := by
          rw [← card_union_of_disjoint hAB_disj, hAB_union]; omega
        have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hAB_union]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
        let A_first : Fin 1 → Finset (Fin (Aset.card + Bset.card)) := fun _ =>
          Finset.univ.filter fun i => xs i ∉ b3
        let f_avoid : Fin (Aset.card + Bset.card) → Finset (Fin 1) := fun i =>
          if xs i ∉ b3 then Finset.univ else ∅
        let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
          let v := xs i
          (if d4 v = 0 then 6 else if v ∈ b3 then 3 else 4) - (if i.1 = 0 ∧ d4 v = 1 then 1 else 0)
        let forbid_mid : Fin (Aset.card + Bset.card) → Finset (Fin 7) := fun i =>
          Finset.univ.filter fun j : Fin 7 => xs i ∈ (eL4.symm j).1
        let io_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
          let v := xs i
          if d4 v = 0 then 8 else if v ∈ b3 then 4 else 6
        have hforb_card : ∀ i, (forbid_mid i).card = d4 (xs i) := fun i => by
          refine Finset.card_bij (fun j _ => (eL4.symm j).1) (fun j hj => ?_)
            (fun a _ b _ h => eL4.symm.injective (Subtype.ext h)) (fun b hb => ?_)
          · exact mem_filter.mpr ⟨(mem_filter.mp (eL4.symm j).2).1, (mem_filter.mp (eL4.symm j).2).2, (mem_filter.mp hj).2⟩
          · obtain ⟨hbL, hb4c, hxb⟩ := mem_filter.mp hb
            refine ⟨eL4 ⟨b, mem_filter.mpr ⟨hbL, hb4c⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · simpa [Equiv.symm_apply_apply] using hxb
            · simp [Equiv.symm_apply_apply]
        have hforb_sum : ∑ i : Fin (Aset.card + Bset.card), (forbid_mid i).card = W1.card := by
          calc ∑ i, (forbid_mid i).card = ∑ i, d4 (xs i) := sum_congr rfl fun i _ => hforb_card i
            _ = ∑ v ∈ P, d4 v := Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
                (fun v hv => by rw [← hAB_union] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩)
                (fun _ _ => rfl)
            _ = W1.card := by
                rw [hP_eq, sum_union hdisjW]
                have h0 : ∑ v ∈ W0, d4 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp hv).2
                have h1 : ∑ v ∈ W1, d4 v = W1.card := by
                  rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
                omega
        have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 7 := fun i => by
          rw [hforb_card i]; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
          dsimp only [need_mid]; split_ifs <;> omega
        have h1blk0 : ∀ b : ↑L3, c3 b = ⟨0, by omega⟩ → b.1 = b3 := fun b hb => by
          by_cases h4 : b.1 ∈ L4
          · simp only [c3, dif_pos h4] at hb; have := congrArg (fun z : Fin 8 => z.1) hb; dsimp only at this; omega
          · have hmem : b.1 ∈ L4 ∪ L3_only := hL3_sp ▸ b.2
            rcases mem_union.mp hmem with h4' | h3
            · exact absurd h4' h4
            · rw [hb3_eq] at h3; exact mem_singleton.mp h3
        have h1blk_mid : ∀ j : Fin 7, ∀ b : ↑L3, c3 b = ⟨1 + j.1, by have := j.2; omega⟩ → b.1 = (eL4.symm j).1 := fun j b hb => by
          by_cases h4 : b.1 ∈ L4
          · simp only [c3, dif_pos h4] at hb
            have h1 : eL4 ⟨b.1, h4⟩ = j := Fin.ext (by have := congrArg (fun z : Fin 8 => z.1) hb; dsimp only at this; omega)
            have h2 : (⟨b.1, h4⟩ : ↑L4) = eL4.symm j := by rw [← h1, Equiv.symm_apply_apply]
            exact congrArg Subtype.val h2
          · simp only [c3, dif_neg h4] at hb; have := congrArg (fun z : Fin 8 => z.1) hb; dsimp only at this; omega
        have hcard_m : Aset.card + Bset.card = W0.card + W1.card := by
          rw [← card_union_of_disjoint hAB_disj, hAB_union, hP_eq, card_union_of_disjoint hdisjW]
        let c10 := (W1 \ b3).card
        let c11 := (W1 ∩ b3).card
        have hcW1 : c10 + c11 = W1.card := card_sdiff_add_card_inter W1 b3
        have hc11_le1 : c11 ≤ 1 := by
          have hsub : W1 ∩ b3 ⊆ b3.filter fun v => d4 v = 1 := fun v hv =>
            mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩
          exact (card_le_card hsub).trans hb3_W1_le1
        have hsum_need : ∑ i : Fin (Aset.card + Bset.card), need_mid i =
            6 * W0.card + 4 * c10 + 3 * c11 - (if W0.card = 0 then 1 else 0) := by
          let fbase : Fin 13 → ℕ := fun v => if d4 v = 0 then 6 else if v ∈ b3 then 3 else 4
          have hsum_base : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = 6 * W0.card + 4 * c10 + 3 * c11 := by
            have hbij : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = ∑ v ∈ P, fbase v :=
              Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
                (fun v hv => by rw [← hAB_union] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩)
                (fun _ _ => rfl)
            rw [hbij, hP_eq, sum_union hdisjW]
            have hW0_sum : ∑ v ∈ W0, fbase v = 6 * W0.card := by
              calc ∑ v ∈ W0, fbase v = ∑ _v ∈ W0, 6 := sum_congr rfl fun v hv => by simp [fbase, (mem_filter.mp hv).2]
                _ = 6 * W0.card := by rw [sum_const, smul_eq_mul]; ring
            have hW1_sum : ∑ v ∈ W1, fbase v = 4 * c10 + 3 * c11 := by
              rw [← sdiff_union_inter W1 b3, sum_union (disjoint_sdiff_inter W1 b3)]
              have h1 : ∑ v ∈ W1 \ b3, fbase v = 4 * c10 := by
                calc ∑ v ∈ W1 \ b3, fbase v = ∑ _v ∈ W1 \ b3, 4 := sum_congr rfl fun v hv => by
                      have h1' : d4 v = 1 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                      have hn : v ∉ b3 := (mem_sdiff.mp hv).2
                      simp [fbase, h1', hn]
                  _ = 4 * c10 := by rw [sum_const, smul_eq_mul]; ring
              have h2 : ∑ v ∈ W1 ∩ b3, fbase v = 3 * c11 := by
                calc ∑ v ∈ W1 ∩ b3, fbase v = ∑ _v ∈ W1 ∩ b3, 3 := sum_congr rfl fun v hv => by
                      have h1' : d4 v = 1 := (mem_filter.mp (mem_inter.mp hv).1).2
                      have hm : v ∈ b3 := (mem_inter.mp hv).2
                      simp [fbase, h1', hm]
                  _ = 3 * c11 := by rw [sum_const, smul_eq_mul]; ring
              omega
            omega
          let i0 : Fin (Aset.card + Bset.card) := ⟨0, hm_pos⟩
          have hsp1 := add_sum_erase Finset.univ need_mid (mem_univ i0)
          have hsp2 := add_sum_erase Finset.univ (fun i => fbase (xs i)) (mem_univ i0)
          have hrest : ∑ i ∈ Finset.univ.erase i0, need_mid i = ∑ i ∈ Finset.univ.erase i0, fbase (xs i) :=
            sum_congr rfl fun i hi => by
              have hne : i.1 ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
              simp [need_mid, fbase, hne]
          by_cases hw0 : W0.card = 0
          · have hxs0_d1 : d4 (xs i0) = 1 := by
              have hp : d4 (xs i0) ≤ 1 := (mem_filter.mp (hxs_P i0)).2
              by_contra hne1; have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i0, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩; omega
            have h0eq : need_mid i0 = fbase (xs i0) - 1 := by simp [need_mid, fbase, i0, hxs0_d1]
            have hfb_pos : 1 ≤ fbase (xs i0) := by dsimp only [fbase]; split_ifs <;> omega
            rw [if_pos hw0]; omega
          · have hW0ne : W0.Nonempty := Finset.card_pos.mp (by omega)
            have hAeq : Aset = W0 := if_pos hW0ne
            have hxs0_d0 : d4 (xs i0) = 0 := by
              have hApos : 0 < Aset.card := by rw [hAeq]; exact Finset.card_pos.mpr hW0ne
              have h0 : xs i0 ∈ Aset := (hxs_A i0).mpr hApos
              rw [hAeq] at h0; exact (mem_filter.mp h0).2
            have h0eq : need_mid i0 = fbase (xs i0) := by simp [need_mid, fbase, i0, hxs0_d0]
            rw [if_neg hw0]; omega
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          precover_from_parts L (f := 1) (d := 7) (l := 0) (by omega) (by omega)
            c3 (Equiv.refl (Fin 8)) xs hxs_inj A_first (fun t => Fin.elim0 t)
            need_mid forbid_mid hfeas
            (fun t i hi b hb => by
              have hemb : (Equiv.refl (Fin 8)) (embFirst (show 1 + 7 + 0 ≤ 8 by omega) t) = ⟨0, by omega⟩ :=
                Fin.ext (by have := t.2; simp only [Equiv.refl_apply, embFirst]; omega)
              rw [hemb] at hb; rw [h1blk0 b hb]; exact (mem_filter.mp hi).2)
            (fun j i hnf b hb => by
              have hemb : (Equiv.refl (Fin 8)) (embMid (show 1 + 7 + 0 ≤ 8 by omega) j) = ⟨1 + j.1, by have := j.2; omega⟩ :=
                Fin.ext (by simp [embMid])
              rw [hemb] at hb; rw [h1blk_mid j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
            (fun t => Fin.elim0 t)
            (fun t i hi => by
              have ht0 : t.1 = 0 := by have := t.2; omega
              have hemb : (Equiv.refl (Fin 8)) (embFirst (show 1 + 7 + 0 ≤ 8 by omega) t) = ⟨0, by omega⟩ :=
                Fin.ext (by simp only [Equiv.refl_apply, embFirst]; exact ht0)
              rw [hemb]
              have hnb : xs i ∉ b3 := (mem_filter.mp hi).2
              have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
              change _ + 3 * d4 (xs i) + _ = 12 at h12
              have h3z := hd3_eq (xs i); rw [if_neg hnb] at h3z
              have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
              have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨0, by omega⟩ b3 h1blk0 hnb
              have hAf_le : (A_first t).card ≤ W0.card + W1.card := by
                calc (A_first t).card ≤ Finset.univ.card := card_le_card (subset_univ _)
                  _ = Aset.card + Bset.card := by simp
                  _ = W0.card + W1.card := hcard_m
              exact le_trans (by omega) hav)
            (fun t => Fin.elim0 t)
            io_mid
            (fun j i hnf => by
              have hemb : (Equiv.refl (Fin 8)) (embMid (show 1 + 7 + 0 ≤ 8 by omega) j) = ⟨1 + j.1, by have := j.2; omega⟩ :=
                Fin.ext (by simp [embMid])
              rw [hemb]
              have hnot : xs i ∉ (eL4.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
              have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
              change _ + 3 * d4 (xs i) + _ = 12 at h12
              have h3i := hd3_eq (xs i)
              have hjb4 : (eL4.symm j).1.card = 4 := (mem_filter.mp (eL4.symm j).2).2
              have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
              dsimp only [io_mid]
              by_cases hd0 : d4 (xs i) = 0
              · have hnb := hW0_disj_b3 (xs i) (mem_filter.mpr ⟨mem_univ _, hd0⟩)
                rw [if_pos hd0]; rw [if_neg hnb] at h3i
                have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨1 + j.1, by have := j.2; omega⟩ (eL4.symm j).1 (h1blk_mid j) hnot
                exact le_trans (by omega) hav
              · have hd1 : d4 (xs i) = 1 := by omega
                rw [if_neg hd0]
                obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 (xs i); omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
                obtain ⟨hBL, hB4, hxiB⟩ := mem_filter.mp hB
                have hne : (eL4.symm j).1 ≠ B := fun heq => hnot (heq ▸ hxiB)
                have hint := hL4_all_inter _ (eL4.symm j).2 B (mem_filter.mpr ⟨hBL, hB4⟩) hne
                have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) ⟨1 + j.1, by have := j.2; omega⟩ (eL4.symm j).1 B (h1blk_mid j) hnot hBL (by omega) hxiB hint
                refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega)
            f_avoid
            (fun i u hu => by
              have hnot : xs i ∉ b3 := by
                have hb3_L3 : b3 ∈ L3 := by rw [hL3_sp]; exact mem_union_right _ hb3_mem
                have hc0 : c3 ⟨b3, hb3_L3⟩ = (Equiv.refl (Fin 8)) (embFirst (show 1 + 7 + 0 ≤ 8 by omega) u) := by
                  have hnb4 : b3 ∉ L4 := fun h => by have := (mem_filter.mp h).2; omega
                  simp only [c3, dif_neg hnb4, Equiv.refl_apply, embFirst]
                  exact Fin.ext (by have := u.2; dsimp only; omega)
                exact hu ⟨b3, hb3_L3⟩ hc0
              dsimp only [f_avoid]; rw [if_pos hnot]; exact mem_univ u)
            (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
              have hf_eq : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card = if xs i ∉ b3 then 1 else 0 := by
                by_cases hnb : xs i ∉ b3
                · have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = Finset.univ := by
                    ext u; simp [A_first, hnb]
                  rw [this, if_pos hnb]; simp
                · have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = ∅ := by
                    ext u; simp [A_first, hnb]
                  rw [this, if_neg hnb]; simp
              have hfa_eq : (f_avoid i).card = if xs i ∉ b3 then 1 else 0 := by
                dsimp only [f_avoid]; split_ifs <;> simp
              simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero]
              rw [hf_eq, hfa_eq]
              rw [hsum_need] at hdM
              rw [hforb_sum] at hDF
              have hM_le : M ≤ W0.card + W1.card := by omega
              have hD_s1 : s = 1 → D ≤ M := fun h => by rw [h, one_mul] at hDsM; exact hDsM
              have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
              have hc_pos_10 : d4 (xs i) = 1 → xs i ∉ b3 → 1 ≤ c10 := fun h1 hnb =>
                Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hnb⟩⟩
              have hc_pos_11 : d4 (xs i) = 1 → xs i ∈ b3 → 1 ≤ c11 := fun h1 hmb =>
                Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hmb⟩⟩
              dsimp only [need_mid, io_mid]
              by_cases hd0 : d4 (xs i) = 0
              · have hnb := hW0_disj_b3 (xs i) (mem_filter.mpr ⟨mem_univ _, hd0⟩)
                simp only [if_pos hd0, if_pos hnb, if_neg hnb]; split_ifs at hdM ⊢ <;> omega
              · have hd1 : d4 (xs i) = 1 := by omega
                by_cases hmb : xs i ∈ b3
                · have := hc_pos_11 hd1 hmb
                  have hnb : ¬ xs i ∉ b3 := not_not.mpr hmb
                  simp only [if_neg hd0, if_pos hmb, if_neg hnb]; split_ifs at hdM ⊢ <;> omega
                · have := hc_pos_10 hd1 hmb
                  simp only [if_neg hd0, if_neg hmb, if_pos hmb]; split_ifs at hdM ⊢ <;> omega)
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
          (fun v hv => (hxs_ran v).mp (by rw [hAB_union]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
        · have hc := hN0_cov ⟨0, hm_pos⟩
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
          have hf0 : (Finset.univ.filter fun u : Fin 1 => (⟨0, hm_pos⟩ : Fin _) ∈ A_first u).card =
              if xs ⟨0, hm_pos⟩ ∉ b3 then 1 else 0 := by
            by_cases hnb : xs ⟨0, hm_pos⟩ ∉ b3
            · rw [if_pos hnb]; have : (Finset.univ.filter fun u : Fin 1 => (⟨0, hm_pos⟩ : Fin _) ∈ A_first u) = Finset.univ := by ext u; simp [A_first, hnb]
              rw [this]; simp
            · rw [if_neg hnb]; have : (Finset.univ.filter fun u : Fin 1 => (⟨0, hm_pos⟩ : Fin _) ∈ A_first u) = ∅ := by ext u; simp [A_first, hnb]
              rw [this]; simp
          rw [hf0] at hc
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
          change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + _ = 12 at h12
          have h3z := hd3_eq (xs ⟨0, hm_pos⟩)
          have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
          by_cases hd0 : d4 (xs ⟨0, hm_pos⟩) = 0
          · have hnb := hW0_disj_b3 (xs ⟨0, hm_pos⟩) (mem_filter.mpr ⟨mem_univ _, hd0⟩)
            dsimp only [need_mid] at hc; simp only [true_and, if_pos hd0, if_pos hnb, if_neg hnb] at hc h3z
            split_ifs at hc <;> omega
          · dsimp only [need_mid] at hc; split_ifs at hc h3z <;> omega
        · intro i hi
          have hc := hN0_cov i
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
          have hfi : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card = if xs i ∉ b3 then 1 else 0 := by
            by_cases hnb : xs i ∉ b3
            · rw [if_pos hnb]; have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = Finset.univ := by ext u; simp [A_first, hnb]
              rw [this]; simp
            · rw [if_neg hnb]; have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = ∅ := by ext u; simp [A_first, hnb]
              rw [this]; simp
          rw [hfi] at hc
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          change _ + 3 * d4 (xs i) + _ = 12 at h12
          have h3z := hd3_eq (xs i)
          have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
          have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          have hnot_d0 : d4 (xs i) ≠ 0 := by
            intro hd0
            have hW0ne : W0.Nonempty := ⟨xs i, mem_filter.mpr ⟨mem_univ _, hd0⟩⟩
            have hAeq : Aset = W0 := if_pos hW0ne
            have hiA : i.1 < Aset.card := (hxs_A i).mp (by rw [hAeq]; exact mem_filter.mpr ⟨mem_univ _, hd0⟩); have hAcard : Aset.card = W0.card := congrArg card hAeq; omega
          dsimp only [need_mid] at hc; split_ifs at hc h3z <;> omega

end E19H44Core

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1

/-- H1: `n = 13`, `n_4 = 8`, `9 ≤ |L_3| ≤ 10`, `33 ≤ |L| ≤ 36`, no `3x4` disjoint, `12 ≤ |W|`, `hMcore`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  9 ≤ L3.card → L3.card ≤ 10 → 33 ≤ L.card → L.card ≤ 36 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 8 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, `n_4 = 7`, `9 ≤ |L_3| ≤ 12`, `33 ≤ |L| ≤ 39`, no `3x4` disjoint, `12 ≤ |W|`, `hMcore`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  9 ≤ L3.card → L3.card ≤ 12 → 33 ≤ L.card → L.card ≤ 39 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 7 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hge7 hle12 hLlo hLhi hW12 hb4 hn4_lo hn4_hi hno34
  have h78 := E19H44Core.count_4_3_eq_78 L hsize hlin hcov hb4
  set L4 := L.filter fun b => b.card = 4
  change 3 * L4.card + 2 * L3.card + L.card = 78 at h78
  have hL4_sub : L4 ⊆ L3 := fun b hb => by
    obtain ⟨hbL, h4⟩ := mem_filter.mp hb; exact mem_filter.mpr ⟨hbL, by omega⟩
  have hL4_le_L3 : L4.card ≤ L3.card := card_le_card hL4_sub
  by_cases hn4_8 : L4.card = 8
  · by_cases hL3_8 : L3.card = 8
    · exact (E19H44Core.close_n4_eq_8_n3_0 L hsize hlin hcov hb4 hMcore hn4_8 hL3_8).elim
    · exact h1 L hsize hlin hcov hMcore (by change 9 ≤ L3.card; omega) (by change L3.card ≤ 10; omega)
        hLlo (by omega) hW12 hb4 hn4_8 hno34
  · have hn4_7 : L4.card = 7 := by omega
    by_cases hL3_7 : L3.card = 7
    · exact (E19H44Core.close_n4_eq_7_n3_0 L hsize hlin hcov hb4 hMcore hn4_7 hL3_7).elim
    · by_cases hL3_8 : L3.card = 8
      · exact (E19H44Core.close_n4_eq_7_n3_1 L hsize hlin hcov hb4 hMcore hn4_7 hL3_8).elim
      · exact h2 L hsize hlin hcov hMcore (by change 9 ≤ L3.card; omega) hle12
          hLlo (by omega) hW12 hb4 hn4_7 hno34

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1

end
