import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1` (`n = 13`, `n_4 = 5`, `7 ≤ |L_3| ≤ 11`, `¬ ∃ 6-col`, `∃ 7-col`)

Exports the shared `k = 7` Tutte-augmented dynamic-future precover core `E19L1H1Core`
(including `L_2`-forest extraction, `close_of_forest_precover`, `tutte_r4_match`,
`tutte_r5_t0_match`, `w11_match`, `build_precover_dynamic_future_tutte`, `exists_w2min_col7`,
`P_counting_bounds_k7`, and `exists_lex_schedule_k7`) and splits `L1.R1.H1` by `|L_3|`:
- `H1`: `7 ≤ |L_3| ≤ 9` (`2 ≤ n_3 ≤ 4`);
- `H2`: `10 ≤ |L_3| ≤ 11` (`5 ≤ n_3 ≤ 6`).
-/

section

open Finset E19H43Core
open scoped Classical

namespace E19L1H1Core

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
theorem tutte_cover_with_deficiency {V : Type*} [Fintype V] [DecidableEq V]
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


lemma staircase_matching (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) :
    ∀ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f →
      (∀ i : Fin r, i.1 + 1 ≤ (E.filter fun e => f i ∈ e).card) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ i : Fin r, ∃ e ∈ M, f i ∈ e := by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅, empty_subset E, fun _ h => absurd h (notMem_empty _), fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r → Fin 13 := fun i => f ⟨i.1, by omega⟩
    have hf'inj : Function.Injective f' := fun i j hij => Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0, hM0E, hM0match, hM0cov⟩ := ih f' hf'inj fun i => hdeg ⟨i.1, by omega⟩
    let A' : Finset (Fin 13) := univ.image f'
    have hA'card : A'.card = r := by rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin]
    let M' : Finset (Finset (Fin 13)) := M0.filter fun e => (e ∩ A').Nonempty
    have hM'E : M' ⊆ E := (filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨e, heM0, hfe⟩ := hM0cov i
      exact ⟨e, mem_filter.mpr ⟨heM0, ⟨f' i, mem_inter.mpr ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
    let v : Fin 13 := f ⟨r, by omega⟩
    by_cases hvcov : ∃ e ∈ M', v ∈ e
    · refine ⟨M', hM'E, hM'match, fun i => ?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
        rw [hfeq]; exact hvcov
    · push Not at hvcov
      let badPart (e : Finset (Fin 13)) : Finset (Fin 13) := if e ⊆ A' then e else e \ A'
      let BAD : Finset (Fin 13) := M'.biUnion badPart
      have hbad_le : BAD.card ≤ r := by
        have h1 : BAD.card ≤ ∑ e ∈ M', (badPart e).card := card_biUnion_le
        have h2 : ∑ e ∈ M', (badPart e).card = ∑ e ∈ M', (e ∩ A').card := by
          refine sum_congr rfl fun e he => ?_
          have he2 : e.card = 2 := hE2 e (hM'E he)
          have hpos : 1 ≤ (e ∩ A').card := card_pos.mpr (mem_filter.mp he).2
          have hsplit : (e ∩ A').card + (e \ A').card = e.card := card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e ∩ A').card < 2 := by
              by_contra hge
              have heq : e ∩ A' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev := E.filter fun e => v ∈ e
      let Nv : Finset (Fin 13) := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2 => by
            have he1 := hE2 e₁ (mem_filter.mp h1).1
            have he2 := hE2 e₂ (mem_filter.mp h2).1
            have hvw : v ≠ w := (mem_erase.mp hw1).1.symm
            have h1eq : e₁ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw, he1])).symm
            have h2eq : e₂ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw, he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e ∈ Ev, (e.erase v).card
            = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he => by
                rw [card_erase_of_mem (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
          _ = Ev.card := by simp
      have hNv_ge : r + 1 ≤ Nv.card := by rw [hNv_card]; exact hdeg ⟨r, by omega⟩
      have hex_w : ∃ w ∈ Nv, w ∉ BAD := by
        by_contra hall; push Not at hall
        have := card_le_card (show Nv ⊆ BAD from hall); omega
      obtain ⟨w, hwNv, hwnotBAD⟩ := hex_w
      obtain ⟨evw, hevw_Ev, hw_er⟩ := mem_biUnion.mp hwNv
      have hevw_E : evw ∈ E := (mem_filter.mp hevw_Ev).1
      have hv_evw : v ∈ evw := (mem_filter.mp hevw_Ev).2
      have hvw_ne : v ≠ w := (mem_erase.mp hw_er).1.symm
      have hw_evw : w ∈ evw := (mem_erase.mp hw_er).2
      have hevw_eq : evw = {v, w} := (eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne, hE2 evw hevw_E])).symm
      have hvw_E : ({v, w} : Finset (Fin 13)) ∈ E := hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0 ∈ M', w ∈ e0
      · obtain ⟨e0, he0M', hwe0⟩ := hwM'
        have hnot_sub : ¬ (e0 ⊆ A') := fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by dsimp only [badPart]; rw [if_pos hsub]; exact hwe0⟩)
        have hwA' : w ∈ A' := by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by
            dsimp only [badPart]; rw [if_neg hnot_sub]; exact mem_sdiff.mpr ⟨hwe0, hwnotA'⟩⟩)
        let M : Finset (Finset (Fin 13)) := insert ({v, w} : Finset (Fin 13)) (M'.erase e0)
        have hME : M ⊆ E := insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : Finset (Fin 13)) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · let u := f' ⟨i.1, hi⟩
          have huA' : u ∈ A' := mem_image_of_mem f' (mem_univ _)
          by_cases huw : u = w
          · exact ⟨{v, w}, mem_insert_self _ _, by change u ∈ {v, w}; rw [huw]; simp⟩
          · obtain ⟨e, heM', hue⟩ := hM'cov u huA'
            have hene0 : e ≠ e0 := fun heq => by
              subst heq
              have hpair : ({u, w} : Finset (Fin 13)) ⊆ e := insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e = {u, w} := (eq_of_subset_of_card_le hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene0, heM'⟩), hue⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset (Finset (Fin 13)) := insert ({v, w} : Finset (Fin 13)) M'
        have hME : M ⊆ E := insert_subset hvw_E hM'E
        have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : Finset (Fin 13)) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ h1' e₂ h2' hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · obtain ⟨e, heM', hfe⟩ := hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
          exact ⟨e, mem_insert_of_mem heM', hfe⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩


lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → f (e i) ≤ f (e j)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmin, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨e', he'⟩ := exists_monotone_perm k (fun i => f (cmin.succAbove i))
    let toFun : Fin (k + 1) → Fin (k + 1) := Fin.cases cmin (fun i => cmin.succAbove (e' i))
    have hinj : Function.Injective toFun := fun a b hab => by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab; exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero => simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab; exact absurd hab (Fin.succAbove_ne cmin (e' i))
        | succ j => simp only [toFun, Fin.cases_succ] at hab; exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero => simp only [Equiv.ofBijective_apply, toFun, Fin.cases_zero]; exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' => simp only [Equiv.ofBijective_apply, toFun, Fin.cases_succ]; exact he' i' j' (Fin.succ_le_succ_iff.mp hij)

lemma exists_staircase_enum (At : Finset (Fin 13)) (score : Fin 13 → ℕ)
    (hcnt : ∀ b : ℕ, (At.filter fun v => score v ≤ b).card ≤ b) :
    ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ At = Finset.univ.image f ∧
      ∀ i : Fin r, i.1 + 1 ≤ score (f i) := by
  let e0 : Fin At.card ≃ ↑At := (Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm, hmono⟩ := exists_monotone_perm At.card (fun i => score (e0 i).1)
  let f : Fin At.card → Fin 13 := fun i => (e0 (perm i)).1
  have hf_inj : Function.Injective f := fun i j hij => perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At = Finset.univ.image f := by
    ext v; simp only [mem_image, mem_univ, true_and, f]
    exact ⟨fun hv => ⟨perm.symm (e0.symm ⟨v, hv⟩), by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card, f, hf_inj, hf_img, fun i => ?_⟩
  by_contra hlt
  have hle : score (f i) ≤ i.1 := by omega
  let sub : Finset (Fin 13) := (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).image f
  have hsub_le : sub ⊆ At.filter fun v => score v ≤ i.1 := by
    intro v hv; obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨(e0 (perm j)).2, (hmono j i (mem_filter.mp hj).2).trans hle⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj => (⟨j.1, by have := (mem_filter.mp hj).2; omega⟩ : Fin (i.1 + 1)))
      (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun x _ => ⟨⟨x.1, by have := x.2; have := i.2; omega⟩,
        mem_filter.mpr ⟨mem_univ _, show x.1 ≤ i.1 by have := x.2; omega⟩, Fin.ext rfl⟩)).trans
      (by rw [card_univ, Fintype.card_fin])
  have := (card_le_card hsub_le).trans (hcnt i.1); omega

-- Section 2: Pair-counting and `L_4` block-degree bounds


lemma exists_peel_order {m : ℕ} (CanLast : Finset (Fin m) → Fin m → Prop)
    (hpeel : ∀ U : Finset (Fin m), U.Nonempty → ∃ c ∈ U, CanLast U c) :
    ∃ ord : Fin m ≃ Fin m,
      ∀ t : Fin m, CanLast (univ.filter fun c => (ord.symm c).1 ≤ t.1) (ord t) := by
  suffices h : ∀ (r : ℕ) (U : Finset (Fin m)), U.card = r →
      ∃ f : Fin r → Fin m, Function.Injective f ∧ univ.image f = U ∧
        ∀ i : Fin r, CanLast (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f j = c) (f i) by
    obtain ⟨f, hfinj, hfimg, hfcan⟩ := h m univ (by simp)
    have hbij : Function.Bijective f :=
      ⟨hfinj, fun y => by
        have hy : y ∈ univ.image f := hfimg.symm ▸ mem_univ y
        obtain ⟨x, _, rfl⟩ := mem_image.mp hy; exact ⟨x, rfl⟩⟩
    let ord : Fin m ≃ Fin m := Equiv.ofBijective f hbij
    refine ⟨ord, fun t => ?_⟩
    have heq : (univ.filter fun c => (ord.symm c).1 ≤ t.1) =
        (univ.filter fun c => ∃ j : Fin m, j.1 ≤ t.1 ∧ f j = c) := by
      ext c; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hle; exact ⟨ord.symm c, hle, ord.apply_symm_apply c⟩
      · rintro ⟨j, hle, rfl⟩
        have : ord.symm (f j) = j := ord.symm_apply_apply j
        rw [this]; exact hle
    rw [heq]; exact hfcan t
  intro r
  induction r with
  | zero =>
    intro U hU
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by rw [card_eq_zero.mp hU]; simp, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro U hU
    obtain ⟨c_last, hcU, hcan⟩ := hpeel U (card_pos.mp (by omega))
    obtain ⟨f0, hf0inj, hf0img, hf0can⟩ := ih (U.erase c_last) (by rw [card_erase_of_mem hcU, hU]; omega)
    let f : Fin (r + 1) → Fin m := fun i => if h : i.1 < r then f0 ⟨i.1, h⟩ else c_last
    have hf0_ne : ∀ j : Fin r, f0 j ≠ c_last := fun j heq => by
      have hm : f0 j ∈ U.erase c_last := hf0img ▸ mem_image_of_mem f0 (mem_univ j)
      exact (mem_erase.mp hm).1 heq
    have hfinj : Function.Injective f := fun i j hij => by
      dsimp only [f] at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (Fin.mk.inj (hf0inj hij))
      · exact absurd hij (hf0_ne ⟨i.1, hi⟩)
      · exact absurd hij.symm (hf0_ne ⟨j.1, hj⟩)
      · exact Fin.ext (by omega)
    have hfimg : univ.image f = U := by
      ext x; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; dsimp only [f]; split_ifs with hi
        · exact mem_of_mem_erase (hf0img ▸ mem_image_of_mem f0 (mem_univ (⟨i.1, hi⟩ : Fin r)))
        · exact hcU
      · intro hxU
        by_cases hxc : x = c_last
        · exact ⟨⟨r, Nat.lt_succ_self r⟩, by dsimp only [f]; rw [dif_neg (Nat.lt_irrefl r)]; exact hxc.symm⟩
        · have hx' : x ∈ univ.image f0 := hf0img.symm ▸ mem_erase.mpr ⟨hxc, hxU⟩
          obtain ⟨j, _, rfl⟩ := mem_image.mp hx'
          exact ⟨(⟨j.1, by omega⟩ : Fin (r + 1)), by dsimp only [f]; rw [dif_pos j.2]⟩
    refine ⟨f, hfinj, hfimg, fun i => ?_⟩
    by_cases hi : i.1 < r
    · have heq : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) =
          (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f0 j = c) := by
        ext c; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hle, rfl⟩
          have hjr : j.1 < r := by omega
          exact ⟨⟨j.1, hjr⟩, hle, by dsimp only [f]; rw [dif_pos hjr]⟩
        · rintro ⟨j, hle, rfl⟩
          exact ⟨⟨j.1, by omega⟩, hle, by dsimp only [f]; rw [dif_pos j.2]⟩
      rw [heq]; dsimp only [f]; rw [dif_pos hi]; exact hf0can ⟨i.1, hi⟩
    · have hir : i.1 = r := by omega
      have heq : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) = U := by
        rw [← hfimg]; ext c; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by omega, h⟩⟩
      rw [heq]; dsimp only [f]; rw [dif_neg hi]; exact hcan

-- Section 3: Sum-of-squares minimal 6-coloring and weight structure

lemma sum_update_two {m : ℕ} (f g : Fin m → ℕ) (c₁ c₂ : Fin m) (hne : c₁ ≠ c₂)
    (hother : ∀ c : Fin m, c ≠ c₁ → c ≠ c₂ → g c = f c) :
    (∑ c : Fin m, g c) + (f c₁ + f c₂) = (∑ c : Fin m, f c) + (g c₁ + g c₂) := by
  have hc2 : c₂ ∈ (Finset.univ : Finset (Fin m)).erase c₁ := mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩
  have h1 : ∑ c : Fin m, g c = g c₁ + g c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, g c := by
    rw [← add_sum_erase _ g (mem_univ c₁), ← add_sum_erase _ g hc2, add_assoc]
  have h2 : ∑ c : Fin m, f c = f c₁ + f c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, f c := by
    rw [← add_sum_erase _ f (mem_univ c₁), ← add_sum_erase _ f hc2, add_assoc]
  have hrem : ∑ c ∈ (Finset.univ.erase c₁).erase c₂, g c = ∑ c ∈ (Finset.univ.erase c₁).erase c₂, f c :=
    sum_congr rfl fun c hc => hother c (mem_erase.mp (mem_of_mem_erase hc)).1 (mem_erase.mp hc).1
  omega


lemma sum_d2_eq_twice_L2 (L : Finset (Finset (Fin 13))) :
    ∑ v : Fin 13, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      2 * (L.filter fun e => e.card = 2).card := by
  let L2 := L.filter fun e => e.card = 2
  have h1 : ∑ v : Fin 13, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      ∑ v : Fin 13, ∑ e ∈ L2, if v ∈ e then 1 else 0 := by
    refine sum_congr rfl fun v _ => ?_
    rw [sum_boole, Nat.cast_id]
    congr 1; ext e; simp [L2, and_assoc]
  rw [h1, sum_comm]
  calc ∑ e ∈ L2, ∑ v : Fin 13, (if v ∈ e then 1 else 0)
      = ∑ e ∈ L2, e.card := sum_congr rfl fun e _ => by
          rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp
    _ = ∑ _e ∈ L2, 2 := sum_congr rfl fun e he => (mem_filter.mp he).2
    _ = 2 * L2.card := by simp [mul_comm]

lemma pair_bound_subset (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (S : Finset (Fin 13)) :
    2 * (∑ v ∈ S, (L.filter fun e => e.card = 2 ∧ v ∈ e).card) +
      6 * (L.filter fun b => b.card = 3).card ≤
      S.card * (S.card - 1) + 96 := by
  let L2 := L.filter fun e => e.card = 2
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let L3_3 := L.filter fun b => b.card = 3
  have hL3_part : L3.card = L4.card + L3_3.card := by
    have hu : L3 = L4 ∪ L3_3 := by
      ext b; simp only [L3, L4, L3_3, mem_filter, mem_union]
      constructor
      · rintro ⟨hbL, hb3⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
    have hd : Disjoint L4 L3_3 := disjoint_left.mpr fun b h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hu, card_union_of_disjoint hd]
  have hL_part : L.card = L3.card + L2.card := by
    have hu : L = L3 ∪ L2 := by
      ext b; simp only [L3, L2, mem_filter, mem_union]
      constructor
      · intro hbL; have := hsize b hbL; by_cases h3 : 3 ≤ b.card; exact Or.inl ⟨hbL, h3⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, _⟩ | ⟨hbL, _⟩) <;> exact hbL
    have hd : Disjoint L3 L2 := disjoint_left.mpr fun b h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hu, card_union_of_disjoint hd]
  have h78 := count_4_3_eq_78 L hsize hlin hcov hb4
  have hL2_card : L2.card + 3 * L3_3.card = 48 := by
    change 3 * L4.card + 2 * L3.card + L.card = 78 at h78
    change L4.card = 5 at hn4
    omega
  let Q := Finset.univ \ S
  have hsum_all : (∑ v ∈ S, (L.filter fun e => e.card = 2 ∧ v ∈ e).card) +
      (∑ v ∈ Q, (L.filter fun e => e.card = 2 ∧ v ∈ e).card) = 2 * L2.card := by
    rw [← sum_d2_eq_twice_L2 L]
    have hu : S ∪ Q = Finset.univ := by ext v; simp [Q]
    have hd : Disjoint S Q := disjoint_sdiff_self_right
    rw [← sum_union hd, hu]
  have hsum_S : ∑ v ∈ S, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      ∑ e ∈ L2, (e ∩ S).card := by
    have h1 : ∑ v ∈ S, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
        ∑ v ∈ S, ∑ e ∈ L2, if v ∈ e then 1 else 0 := sum_congr rfl fun v _ => by
      rw [sum_boole, Nat.cast_id]; congr 1; ext e; simp [L2, and_assoc]
    rw [h1, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
  have hsum_Q : ∑ v ∈ Q, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      ∑ e ∈ L2, (e ∩ Q).card := by
    have h1 : ∑ v ∈ Q, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
        ∑ v ∈ Q, ∑ e ∈ L2, if v ∈ e then 1 else 0 := sum_congr rfl fun v _ => by
      rw [sum_boole, Nat.cast_id]; congr 1; ext e; simp [L2, and_assoc]
    rw [h1, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
  have hdiff : ∑ e ∈ L2, (e ∩ S).card ≤
      (∑ e ∈ L2, (e ∩ Q).card) + 2 * (L2.filter fun e => e ⊆ S).card := by
    have hpt : ∀ e ∈ L2, (e ∩ S).card ≤ (e ∩ Q).card + (if e ⊆ S then 2 else 0) := fun e he => by
      have he2 : e.card = 2 := (mem_filter.mp he).2
      have hpart : (e ∩ S).card + (e ∩ Q).card = e.card := by
        have hu : (e ∩ S) ∪ (e ∩ Q) = e := by ext x; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
        have hd : Disjoint (e ∩ S) (e ∩ Q) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        rw [← card_union_of_disjoint hd, hu]
      split_ifs with hsub
      · omega
      · have hlt : (e ∩ S).card < 2 := by
          by_contra hge
          have heq : e ∩ S = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact hsub (heq ▸ inter_subset_right)
        omega
    have hsum_le := sum_le_sum hpt
    rw [sum_add_distrib] at hsum_le
    have h2 : ∑ e ∈ L2, (if e ⊆ S then 2 else 0) = 2 * (L2.filter fun e => e ⊆ S).card := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
    omega
  have hL2S_le : 2 * (L2.filter fun e => e ⊆ S).card ≤ S.card * (S.card - 1) := by
    have hsub : L2.filter (fun e => e ⊆ S) ⊆ S.powersetCard 2 := fun e he =>
      mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2⟩
    have hle := card_le_card hsub
    rw [card_powersetCard, Nat.choose_two_right] at hle
    have hdiv := Nat.mul_div_le (S.card * (S.card - 1)) 2
    omega
  change 2 * (∑ v ∈ S, (L.filter fun e => e.card = 2 ∧ v ∈ e).card) + 6 * L3_3.card ≤ S.card * (S.card - 1) + 96
  omega

/-- Every 4-block in a linear `n_4 = 5` family on `Fin 13` with no 3 disjoint 4-blocks
    contains at most 3 vertices of `W_1` (`d_4(v) = 1`). -/


-- Helper: convert a SimpleGraph matching on Fin 13 into a Finset of 2-element blocks in E
lemma subgraph_matching_to_finset (E : Finset (Finset (Fin 13)))
    (G : SimpleGraph (Fin 13))
    (hG_adj : ∀ u v : Fin 13, G.Adj u v → ({u, v} : Finset (Fin 13)) ∈ E)
    (M : G.Subgraph) (hM : M.IsMatching)
    (T : Finset (Fin 13)) (hT : ∀ v ∈ T, v ∈ M.verts) :
    ∃ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ v ∈ T, ∃ e ∈ M', v ∈ e := by
  let M' : Finset (Finset (Fin 13)) := E.filter fun e => ∃ u v : Fin 13, e = {u, v} ∧ M.Adj u v
  refine ⟨M', filter_subset _ E, ?_, ?_⟩
  · intro e₁ h1 e₂ h2 hne
    obtain ⟨_, u₁, v₁, rfl, hadj₁⟩ := mem_filter.mp h1
    obtain ⟨_, u₂, v₂, rfl, hadj₂⟩ := mem_filter.mp h2
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [mem_insert, mem_singleton] at hx1 hx2
    have hmatch_eq : ∀ a b c : Fin 13, M.Adj a b → M.Adj a c → b = c := fun a b c h1 h2 =>
      hM.eq_of_adj_left h1 h2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · subst h; exact hne (by rw [hmatch_eq x v₁ v₂ hadj₁ hadj₂])
    · subst h; exact hne (by rw [hmatch_eq x v₁ u₂ hadj₁ hadj₂.symm, pair_comm])
    · subst h; exact hne (by rw [hmatch_eq x u₁ v₂ hadj₁.symm hadj₂, pair_comm])
    · subst h; exact hne (by rw [hmatch_eq x u₁ u₂ hadj₁.symm hadj₂.symm])
  · intro v hv
    obtain ⟨w, hvw, _⟩ := hM (hT v hv)
    refine ⟨{v, w}, mem_filter.mpr ⟨hG_adj v w hvw.adj_sub, v, w, rfl, hvw⟩, mem_insert_self v {w}⟩

-- Helper: w = 11 matching (|V \ S| = 2, |A| <= 2, every v in A has deg_E >= 1)
lemma w11_match (E : Finset (Finset (Fin 13))) (S A : Finset (Fin 13))
    (hE2 : ∀ e ∈ E, e.card = 2)
    (hEdisj : ∀ e ∈ E, Disjoint e S)
    (hS11 : S.card = 11)
    (hAsub : A ⊆ univ \ S)
    (hdeg : ∀ v ∈ A, 1 ≤ (E.filter fun e => v ∈ e).card) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ v ∈ A, ∃ e ∈ M, v ∈ e := by
  by_cases hAne : A.Nonempty
  · obtain ⟨v, hvA⟩ := hAne
    obtain ⟨e, heF⟩ := card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hdeg v hvA))
    obtain ⟨heE, _hve⟩ := mem_filter.mp heF
    have hcomp_card : (univ \ S).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS11]
    have he_sub : e ⊆ univ \ S := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ x, disjoint_left.mp (hEdisj e heE) hx⟩
    have he_eq : e = univ \ S := eq_of_subset_of_card_le he_sub (by rw [hE2 e heE, hcomp_card])
    refine ⟨{e}, singleton_subset_iff.mpr heE, ?_, fun u hu => ⟨e, mem_singleton_self e, he_eq ▸ hAsub hu⟩⟩
    intro e₁ h1 e₂ h2 hne
    rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne
    exact absurd rfl hne
  · rw [not_nonempty_iff_eq_empty] at hAne
    exact ⟨∅, empty_subset E, fun _ h => absurd h (notMem_empty _), fun _ h => absurd (hAne ▸ h) (notMem_empty _)⟩

-- Helper: any 4-vertex L_2-independent set A where every v in A has d4(v)+d3(v) <= 2 is a 4-block in L
private lemma indep4_is_block4 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (A : Finset (Fin 13)) (hA4 : A.card = 4)
    (hdegL3 : ∀ v ∈ A, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2)
    (hindep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ({u, v} : Finset (Fin 13)) ∉ L.filter fun e => e.card = 2) :
    A ∈ L := by
  obtain ⟨v₀, hv₀A⟩ := card_pos.mp (by omega : 0 < A.card)
  let B₀ := L.filter fun b => 3 ≤ b.card ∧ v₀ ∈ b
  have hhit : ∀ u ∈ A.erase v₀, ∃ b ∈ B₀, u ∈ b := by
    intro u hu
    have huv : v₀ ≠ u := (mem_erase.mp hu).1.symm
    obtain ⟨e, heL, hv₀e, hue⟩ := hcov v₀ u huv
    by_cases he2 : e.card = 2
    · exfalso
      have he_eq : e = {v₀, u} := (eq_of_subset_of_card_le
        (insert_subset hv₀e (singleton_subset_iff.mpr hue)) (by rw [card_pair huv, he2])).symm
      exact hindep v₀ hv₀A u (mem_of_mem_erase hu) huv (mem_filter.mpr ⟨he_eq ▸ heL, by rw [card_pair huv]⟩)
    · have he_ge2 : 2 ≤ e.card := by
        have := card_le_card (insert_subset hv₀e (singleton_subset_iff.mpr hue))
        rw [card_pair huv] at this; exact this
      exact ⟨e, mem_filter.mpr ⟨heL, by omega, hv₀e⟩, hue⟩
  have hex_b : ∃ b ∈ B₀, 2 ≤ (b ∩ A.erase v₀).card := by
    by_contra hall; push Not at hall
    have hsub : A.erase v₀ ⊆ B₀.biUnion (fun b => b ∩ A.erase v₀) := fun u hu => by
      obtain ⟨b, hb, hub⟩ := hhit u hu
      exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hub, hu⟩⟩
    have hc1 : (A.erase v₀).card ≤ ∑ b ∈ B₀, (b ∩ A.erase v₀).card :=
      (card_le_card hsub).trans card_biUnion_le
    have hc2 : ∑ b ∈ B₀, (b ∩ A.erase v₀).card ≤ ∑ _b ∈ B₀, 1 :=
      sum_le_sum fun b hb => by have := hall b hb; omega
    have hc3 : (A.erase v₀).card = 3 := by rw [card_erase_of_mem hv₀A, hA4]
    have hc4 : B₀.card ≤ 2 := hdegL3 v₀ hv₀A
    simp only [sum_const, smul_eq_mul, mul_one] at hc2
    omega
  obtain ⟨b, hbB₀, hb2⟩ := hex_b
  have hbL : b ∈ L := (mem_filter.mp hbB₀).1
  have hv₀b : v₀ ∈ b := (mem_filter.mp hbB₀).2.2
  have hbA_ge3 : 3 ≤ (b ∩ A).card := by
    have hsub : insert v₀ (b ∩ A.erase v₀) ⊆ b ∩ A :=
      insert_subset (mem_inter.mpr ⟨hv₀b, hv₀A⟩) (fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_of_mem_erase (mem_inter.mp hx).2⟩)
    have hnot : v₀ ∉ b ∩ A.erase v₀ := fun h => (mem_erase.mp (mem_inter.mp h).2).1 rfl
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hc; omega
  by_cases hsubA : A ⊆ b
  · have hEq : A = b := eq_of_subset_of_card_le hsubA (by have := hb4 b hbL; omega)
    exact hEq ▸ hbL
  · exfalso
    obtain ⟨w, hwA, hwnb⟩ := not_subset.mp hsubA
    let Bw := L.filter fun b' => 3 ≤ b'.card ∧ w ∈ b'
    have hmap : ∀ x ∈ b ∩ A, ∃ b' ∈ Bw, x ∈ b' := fun x hx => by
      have hwx : w ≠ x := fun h => hwnb (h ▸ (mem_inter.mp hx).1)
      obtain ⟨e, heL, hwe, hxe⟩ := hcov w x hwx
      by_cases he2 : e.card = 2
      · exfalso
        have he_eq : e = {w, x} := (eq_of_subset_of_card_le
          (insert_subset hwe (singleton_subset_iff.mpr hxe)) (by rw [card_pair hwx, he2])).symm
        exact hindep w hwA x (mem_inter.mp hx).2 hwx (mem_filter.mpr ⟨he_eq ▸ heL, by rw [card_pair hwx]⟩)
      · have he_ge2 : 2 ≤ e.card := by
          have := card_le_card (insert_subset hwe (singleton_subset_iff.mpr hxe))
          rw [card_pair hwx] at this; exact this
        exact ⟨e, mem_filter.mpr ⟨heL, by omega, hwe⟩, hxe⟩
    let f : {x : Fin 13 // x ∈ b ∩ A} → Bw := fun x => ⟨(hmap x.1 x.2).choose, (hmap x.1 x.2).choose_spec.1⟩
    have hfinj : Function.Injective f := fun x y hxy => by
      by_contra hne
      have hne1 : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      set b' := (f x).1
      have hb'L : b' ∈ L := (mem_filter.mp (f x).2).1
      have hwb' : w ∈ b' := (mem_filter.mp (f x).2).2.2
      have hne_b : b' ≠ b := fun h => hwnb (h ▸ hwb')
      have hxb' : x.1 ∈ b' := (hmap x.1 x.2).choose_spec.2
      have hyb' : y.1 ∈ b' := by
        have hy := (hmap y.1 y.2).choose_spec.2
        have hEq : (f y).1 = b' := congrArg Subtype.val hxy.symm
        exact hEq ▸ hy
      have h2le : 2 ≤ (b' ∩ b).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hxb', (mem_inter.mp x.2).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyb', (mem_inter.mp y.2).1⟩)))
        rw [card_pair hne1] at this; exact this
      have := hlin b' hb'L b hbL hne_b; omega
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Fintype.card_coe] at hle
    have hBw2 : Bw.card ≤ 2 := hdegL3 w hwA
    omega

-- Helper: Tutte matching for |A| = 4, |S| <= 4, all deg >= 2, >=3 deg >= 3, >=3 clean (zero used L2 edges, deg_L3 <= 2)!
set_option maxHeartbeats 800000 in
lemma tutte_r4_match (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (S A : Finset (Fin 13)) (E : Finset (Finset (Fin 13)))
    (hEsub : E ⊆ L.filter fun e => e.card = 2)
    (hS4 : S.card ≤ 4)
    (hAsub : A ⊆ univ \ S)
    (hA4 : A.card = 4)
    (hdegL3 : ∀ v ∈ A, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2)
    (hdeg2 : ∀ v ∈ A, 2 ≤ (E.filter fun e => v ∈ e).card)
    (hdeg3 : 3 ≤ (A.filter fun v => 3 ≤ (E.filter fun e => v ∈ e).card).card)
    (hclean : 3 ≤ (A.filter fun v =>
      ∀ e ∈ L.filter fun e => e.card = 2 ∧ v ∈ e, Disjoint e S → e ∈ E).card) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ v ∈ A, ∃ e ∈ M, v ∈ e := by
  let G : SimpleGraph (Fin 13) := {
    Adj := fun u v => u ≠ v ∧ ({u, v} : Finset (Fin 13)) ∈ E
    symm := ⟨fun u v ⟨hne, hmem⟩ => ⟨hne.symm, by rw [pair_comm]; exact hmem⟩⟩
    loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩
  }
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (mem_filter.mp (hEsub he)).2
  have hGdeg : ∀ v : Fin 13, G.degree v = (E.filter fun e => v ∈ e).card := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun w _ => ({v, w} : Finset (Fin 13))) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hne, hmem⟩ := (SimpleGraph.mem_neighborFinset G v w).mp hw
      exact mem_filter.mpr ⟨hmem, mem_insert_self v {w}⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hne1 : v ≠ w₁ := ((SimpleGraph.mem_neighborFinset G v w₁).mp hw₁).1
      have hmem2 : w₁ ∈ ({v, w₂} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
      rcases mem_insert.mp hmem2 with h | h
      · exact absurd h.symm hne1
      · exact mem_singleton.mp h
    · intro e he
      obtain ⟨heE, hve⟩ := mem_filter.mp he
      have her1 : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, hE2 e heE]
      obtain ⟨w, hw⟩ := card_eq_one.mp her1
      have hw_mem : w ∈ e.erase v := hw ▸ mem_singleton_self w
      have hvw : v ≠ w := (mem_erase.mp hw_mem).1.symm
      have he_eq : e = {v, w} := (eq_of_subset_of_card_le
        (insert_subset hve (singleton_subset_iff.mpr (mem_erase.mp hw_mem).2))
        (by rw [card_pair hvw, hE2 e heE])).symm
      exact ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr ⟨hvw, he_eq ▸ heE⟩, he_eq.symm⟩
  obtain ⟨M, hM, huncov⟩ := tutte_cover_with_deficiency G A 0 fun T => by
    intro GT
    rw [add_zero]
    let bad : Finset GT.ConnectedComponent :=
      (univ : Finset GT.ConnectedComponent).filter
        (fun c => Odd c.supp.ncard ∧ ∀ x ∈ c.supp, x.1 ∈ A)
    have hr_eq : ({c ∈ GT.oddComponents | ∀ x ∈ c.supp, x.1 ∈ A}).ncard = bad.card := by
      rw [← Set.ncard_coe_finset bad]; congr 1; ext c; simp [bad, SimpleGraph.oddComponents]
    rw [hr_eq]
    by_contra hgt
    have hbad_ge : T.card + 1 ≤ bad.card := by omega
    have hge1 : ∀ c ∈ bad, 1 ≤ c.supp.ncard := fun c _ => by
      obtain ⟨x, hx⟩ := c.nonempty_supp
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
    have hsum_le_A : ∑ c ∈ bad, c.supp.ncard ≤ 4 := by
      let allC : Finset ((⊤ : G.Subgraph).deleteVerts (T : Set (Fin 13))).verts :=
        bad.biUnion fun c => c.supp.toFinset
      have hdisj : (bad : Set GT.ConnectedComponent).PairwiseDisjoint (fun c => c.supp.toFinset) :=
        fun c₁ _ c₂ _ hne => Set.disjoint_toFinset.mpr (SimpleGraph.pairwise_disjoint_supp_connectedComponent GT hne)
      have hcard_allC : allC.card = ∑ c ∈ bad, c.supp.ncard := by
        rw [card_biUnion hdisj]
        exact sum_congr rfl fun c _ => (Set.ncard_eq_toFinset_card' c.supp).symm
      have hle : allC.card ≤ A.card := by
        refine card_le_card_of_injOn (fun x => x.1) (fun x hx => ?_) (fun x₁ _ x₂ _ h => Subtype.ext h)
        obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp hc).2.2 x (Set.mem_toFinset.mp hxc)
      omega
    have hbad_le4 : bad.card ≤ 4 := by
      have : bad.card = ∑ _c ∈ bad, 1 := by simp
      have h2 : ∑ _c ∈ bad, 1 ≤ ∑ c ∈ bad, c.supp.ncard := sum_le_sum fun c hc => hge1 c hc
      omega
    have hcomp_deg : ∀ c ∈ bad, ∀ x ∈ c.supp, G.degree x.1 + 1 ≤ c.supp.ncard + T.card := fun c hc x hx => by
      let cVerts : Finset (Fin 13) := univ.filter fun v =>
        ∃ hv : v ∉ (T : Set (Fin 13)),
          (⟨v, ⟨trivial, hv⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (T : Set (Fin 13))).verts) ∈ c.supp
      have hcVerts_le : cVerts.card ≤ c.supp.ncard := by
        let f : {v : Fin 13 // v ∈ cVerts} → ↑c.supp := fun v =>
          let h := (mem_filter.mp v.2).2; ⟨⟨v.1, ⟨trivial, h.choose⟩⟩, h.choose_spec⟩
        have hinj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun z => z.1.1) hab)
        have h1 := Nat.card_le_card_of_injective f hinj
        rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h1; exact h1
      have hsub : insert x.1 (G.neighborFinset x.1) ⊆ cVerts ∪ T := fun v hv => by
        rw [mem_insert, SimpleGraph.mem_neighborFinset] at hv
        rw [mem_union]
        by_cases hvT : v ∈ T
        · exact Or.inr hvT
        · left; rw [mem_filter]; refine ⟨mem_univ _, hvT, ?_⟩
          rcases hv with rfl | hadj
          · exact hx
          · have hadjGT : GT.Adj x ⟨v, ⟨trivial, hvT⟩⟩ :=
              SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, x.2.2, by simp, hvT, hadj⟩)
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
            exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadjGT).symm).trans hx
      have hcard_ins : (insert x.1 (G.neighborFinset x.1)).card = G.degree x.1 + 1 := by
        rw [card_insert_of_notMem (G.notMem_neighborFinset_self x.1), SimpleGraph.card_neighborFinset_eq_degree]
      have hle := card_le_card hsub
      rw [hcard_ins] at hle
      have hun := card_union_le cVerts T
      omega
    have hsing_nb : ∀ c ∈ bad, c.supp.ncard = 1 → ∀ x ∈ c.supp, G.neighborFinset x.1 ⊆ T := fun c hc hc1 x hx v hv => by
      by_contra hvT
      have hadj : G.Adj x.1 v := (SimpleGraph.mem_neighborFinset G x.1 v).mp hv
      have hadjGT : GT.Adj x ⟨v, ⟨trivial, hvT⟩⟩ :=
        SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, x.2.2, by simp, hvT, hadj⟩)
      have hv_supp : (⟨v, ⟨trivial, hvT⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (T : Set (Fin 13))).verts) ∈ c.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
        exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadjGT).symm).trans hx
      have hne_xv : x ≠ ⟨v, ⟨trivial, hvT⟩⟩ := fun h => hadj.ne (congrArg Subtype.val h)
      have h2le : 2 ≤ c.supp.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        have := card_le_card (insert_subset (Set.mem_toFinset.mpr hx) (singleton_subset_iff.mpr (Set.mem_toFinset.mpr hv_supp)))
        rw [card_pair hne_xv] at this; exact this
      omega
    have hTle3 : T.card ≤ 3 := by omega
    by_cases hT0 : T.card = 0
    · obtain ⟨c₀, hc₀⟩ := card_pos.mp (by omega : 0 < bad.card)
      have hc₀_odd : Odd c₀.supp.ncard := (mem_filter.mp hc₀).2.1
      have hc₀_le : c₀.supp.ncard ≤ 4 := by
        have := single_le_sum (fun c _ => Nat.zero_le (c.supp.ncard)) hc₀; omega
      rcases hc₀_odd with ⟨m, hm⟩
      by_cases hm0 : m = 0
      · obtain ⟨x, hx⟩ := c₀.nonempty_supp
        have h1 := hcomp_deg c₀ hc₀ x hx
        have h2 := hdeg2 x.1 ((mem_filter.mp hc₀).2.2 x hx)
        rw [hGdeg] at h1; omega
      · have hc3 : c₀.supp.ncard = 3 := by omega
        let C3 : Finset (Fin 13) := c₀.supp.toFinset.image Subtype.val
        have hC3_card : C3.card = 3 := by
          rw [card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card', hc3]
        have hC3_sub : C3 ⊆ A := fun v hv => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
          exact (mem_filter.mp hc₀).2.2 x (Set.mem_toFinset.mp hx)
        have hdisj : Disjoint C3 (A.filter fun v => 3 ≤ (E.filter fun e => v ∈ e).card) :=
          disjoint_left.mpr fun v hv1 hv2 => by
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hv1
            have hd1 := hcomp_deg c₀ hc₀ x (Set.mem_toFinset.mp hx)
            have hd2 := (mem_filter.mp hv2).2
            rw [hGdeg] at hd1; omega
        have hle := card_le_card (union_subset hC3_sub (filter_subset (fun v => 3 ≤ (E.filter fun e => v ∈ e).card) A))
        rw [card_union_of_disjoint hdisj, hC3_card] at hle; omega
    · by_cases hT1 : T.card = 1
      · have hex1 : ∃ c₀ ∈ bad, c₀.supp.ncard = 1 := by
          by_contra hall; push Not at hall
          have hge3 : ∀ c ∈ bad, 3 ≤ c.supp.ncard := fun c hc => by
            obtain ⟨m, hm⟩ := (mem_filter.mp hc).2.1; have := hall c hc; omega
          have h1 : 3 * bad.card ≤ ∑ c ∈ bad, c.supp.ncard := by
            calc 3 * bad.card = ∑ _c ∈ bad, 3 := by simp [mul_comm]
              _ ≤ ∑ c ∈ bad, c.supp.ncard := sum_le_sum hge3
          omega
        obtain ⟨c₀, hc₀, hc₀1⟩ := hex1
        obtain ⟨x, hx⟩ := c₀.nonempty_supp
        have h1 := hcomp_deg c₀ hc₀ x hx
        have h2 := hdeg2 x.1 ((mem_filter.mp hc₀).2.2 x hx)
        rw [hGdeg] at h1; omega
      · by_cases hT2 : T.card = 2
        · have hall1 : ∀ c ∈ bad, c.supp.ncard = 1 := fun c hc => by
            by_contra hne1
            obtain ⟨m, hm⟩ := (mem_filter.mp hc).2.1
            have hc3 : 3 ≤ c.supp.ncard := by omega
            have hrest : bad.card - 1 ≤ ∑ c' ∈ bad.erase c, c'.supp.ncard := by
              calc bad.card - 1 = (bad.erase c).card := (card_erase_of_mem hc).symm
                _ = ∑ _c' ∈ bad.erase c, 1 := by simp
                _ ≤ ∑ c' ∈ bad.erase c, c'.supp.ncard := sum_le_sum fun c' hc' => hge1 c' (mem_of_mem_erase hc')
            have hsp : ∑ c' ∈ bad, c'.supp.ncard = c.supp.ncard + ∑ c' ∈ bad.erase c, c'.supp.ncard :=
              (add_sum_erase _ _ hc).symm
            omega
          let Cbad : Finset (Fin 13) := bad.biUnion fun c => c.supp.toFinset.image Subtype.val
          have hCbad_card : Cbad.card = bad.card := by
            have hpw : (bad : Set GT.ConnectedComponent).PairwiseDisjoint (fun c => c.supp.toFinset.image Subtype.val) :=
              fun c₁ _ c₂ _ hne => disjoint_left.mpr fun v hv1 hv2 => by
                obtain ⟨x₁, hx1, rfl⟩ := mem_image.mp hv1
                obtain ⟨x₂, hx2, heq⟩ := mem_image.mp hv2
                have hx_eq : x₁ = x₂ := Subtype.ext heq.symm
                exact Set.disjoint_left.mp (SimpleGraph.pairwise_disjoint_supp_connectedComponent GT hne)
                  (Set.mem_toFinset.mp hx1) (hx_eq ▸ Set.mem_toFinset.mp hx2)
            rw [card_biUnion hpw]
            calc ∑ c ∈ bad, (c.supp.toFinset.image Subtype.val).card
                = ∑ _c ∈ bad, 1 := sum_congr rfl fun c hc => by
                    rw [card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card', hall1 c hc]
              _ = bad.card := by simp
          have hCbad_sub : Cbad ⊆ A := biUnion_subset.mpr fun c hc v hv => by
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
            exact (mem_filter.mp hc).2.2 x (Set.mem_toFinset.mp hx)
          have hdisj : Disjoint Cbad (A.filter fun v => 3 ≤ (E.filter fun e => v ∈ e).card) :=
            disjoint_left.mpr fun v hv1 hv2 => by
              obtain ⟨c, hc, hvc⟩ := mem_biUnion.mp hv1
              obtain ⟨x, hx, rfl⟩ := mem_image.mp hvc
              have hd1 := hcomp_deg c hc x (Set.mem_toFinset.mp hx)
              have hd2 := (mem_filter.mp hv2).2
              rw [hGdeg, hall1 c hc] at hd1; omega
          have hle := card_le_card (union_subset hCbad_sub (filter_subset (fun v => 3 ≤ (E.filter fun e => v ∈ e).card) A))
          rw [card_union_of_disjoint hdisj, hCbad_card] at hle; omega
        · have hT3 : T.card = 3 := by omega
          have hbad4 : bad.card = 4 := by omega
          have hall1 : ∀ c ∈ bad, c.supp.ncard = 1 := fun c hc => by
            by_contra hne1
            have hc2 : 2 ≤ c.supp.ncard := by have := hge1 c hc; omega
            have hrest : bad.card - 1 ≤ ∑ c' ∈ bad.erase c, c'.supp.ncard := by
              calc bad.card - 1 = (bad.erase c).card := (card_erase_of_mem hc).symm
                _ = ∑ _c' ∈ bad.erase c, 1 := by simp
                _ ≤ ∑ c' ∈ bad.erase c, c'.supp.ncard := sum_le_sum fun c' hc' => hge1 c' (mem_of_mem_erase hc')
            have hsp : ∑ c' ∈ bad, c'.supp.ncard = c.supp.ncard + ∑ c' ∈ bad.erase c, c'.supp.ncard :=
              (add_sum_erase _ _ hc).symm
            omega
          let Cbad : Finset (Fin 13) := bad.biUnion fun c => c.supp.toFinset.image Subtype.val
          have hCbad_card : Cbad.card = 4 := by
            have hpw : (bad : Set GT.ConnectedComponent).PairwiseDisjoint (fun c => c.supp.toFinset.image Subtype.val) :=
              fun c₁ _ c₂ _ hne => disjoint_left.mpr fun v hv1 hv2 => by
                obtain ⟨x₁, hx1, rfl⟩ := mem_image.mp hv1
                obtain ⟨x₂, hx2, heq⟩ := mem_image.mp hv2
                have hx_eq : x₁ = x₂ := Subtype.ext heq.symm
                exact Set.disjoint_left.mp (SimpleGraph.pairwise_disjoint_supp_connectedComponent GT hne)
                  (Set.mem_toFinset.mp hx1) (hx_eq ▸ Set.mem_toFinset.mp hx2)
            rw [card_biUnion hpw]
            calc ∑ c ∈ bad, (c.supp.toFinset.image Subtype.val).card
                = ∑ _c ∈ bad, 1 := sum_congr rfl fun c hc => by
                    rw [card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card', hall1 c hc]
              _ = bad.card := by simp
              _ = 4 := hbad4
          have hCbad_sub : Cbad ⊆ A := biUnion_subset.mpr fun c hc v hv => by
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
            exact (mem_filter.mp hc).2.2 x (Set.mem_toFinset.mp hx)
          have hCbad_eq : Cbad = A := eq_of_subset_of_card_le hCbad_sub (by rw [hCbad_card, hA4])
          have hAT_disj : Disjoint A T := disjoint_left.mpr fun v hvA hvT => by
            obtain ⟨c, hc, hvc⟩ := mem_biUnion.mp (hCbad_eq ▸ hvA)
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hvc
            exact x.2.2 hvT
          have hNsubT : ∀ v ∈ A, G.neighborFinset v ⊆ T := fun v hvA => by
            obtain ⟨c, hc, hvc⟩ := mem_biUnion.mp (hCbad_eq ▸ hvA)
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hvc
            exact hsing_nb c hc (hall1 c hc) x (Set.mem_toFinset.mp hx)
          let Cclean := A.filter fun v => ∀ e ∈ L.filter fun e => e.card = 2 ∧ v ∈ e, Disjoint e S → e ∈ E
          have hCclean3 : 3 ≤ Cclean.card := hclean
          have hindepA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ({u, v} : Finset (Fin 13)) ∉ L.filter fun e => e.card = 2 := by
            intro u huA v hvA huv hL2
            have hdisjS : Disjoint ({u, v} : Finset (Fin 13)) S := disjoint_left.mpr fun x hx hxS => by
              rcases mem_insert.mp hx with rfl | hx'
              · exact (mem_sdiff.mp (hAsub huA)).2 hxS
              · exact (mem_sdiff.mp (hAsub hvA)).2 ((mem_singleton.mp hx') ▸ hxS)
            have hor : u ∈ Cclean ∨ v ∈ Cclean := by
              by_contra hboth; push Not at hboth
              have hsub : ({u, v} : Finset (Fin 13)) ⊆ A \ Cclean :=
                insert_subset (mem_sdiff.mpr ⟨huA, hboth.1⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hvA, hboth.2⟩))
              have h1 := card_le_card hsub
              rw [card_pair huv, card_sdiff_of_subset (filter_subset _ A)] at h1; omega
            have hinE : ({u, v} : Finset (Fin 13)) ∈ E := by
              rcases hor with huC | hvC
              · exact (mem_filter.mp huC).2 {u, v} (mem_filter.mpr ⟨(mem_filter.mp hL2).1, (mem_filter.mp hL2).2, mem_insert_self u {v}⟩) hdisjS
              · have hvu : ({v, u} : Finset (Fin 13)) ∈ E :=
                  (mem_filter.mp hvC).2 {v, u} (mem_filter.mpr ⟨by rw [pair_comm]; exact (mem_filter.mp hL2).1, by rw [pair_comm]; exact (mem_filter.mp hL2).2, mem_insert_self v {u}⟩) (by rw [pair_comm]; exact hdisjS)
                rw [pair_comm]; exact hvu
            have hvT : v ∈ T := hNsubT u huA ((SimpleGraph.mem_neighborFinset G u v).mpr ⟨huv, hinE⟩)
            exact disjoint_left.mp hAT_disj hvA hvT
          have hAL : A ∈ L := indep4_is_block4 L hlin hcov hb4 A hA4 hdegL3 hindepA
          let R : Finset (Fin 13) := (univ \ S) \ (A ∪ T)
          have hR_ge2 : 2 ≤ R.card := by
            have h1 : (univ \ S).card = 13 - S.card := by rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
            have h2 : (A ∪ T).card ≤ A.card + T.card := card_union_le A T
            have h3 : (univ \ S).card - (A ∪ T).card ≤ R.card := le_card_sdiff (A ∪ T) (univ \ S)
            omega
          obtain ⟨u₁, hu₁R, u₂, hu₂R, hu12⟩ := one_lt_card.mp (by omega : 1 < R.card)
          have hu1_nS : u₁ ∉ S := (mem_sdiff.mp (mem_sdiff.mp hu₁R).1).2
          have hu2_nS : u₂ ∉ S := (mem_sdiff.mp (mem_sdiff.mp hu₂R).1).2
          have hu1_nAT : u₁ ∉ A ∪ T := (mem_sdiff.mp hu₁R).2
          have hu2_nAT : u₂ ∉ A ∪ T := (mem_sdiff.mp hu₂R).2
          obtain ⟨b₁₂, hb₁₂L, hu1b, hu2b⟩ := hcov u₁ u₂ hu12
          have hclean_in_b12 : ∀ v ∈ Cclean, v ∈ b₁₂ := fun v hvC => by
            have hvA : v ∈ A := (mem_filter.mp hvC).1
            have hv_nS : v ∉ S := (mem_sdiff.mp (hAsub hvA)).2
            have hvu1 : v ≠ u₁ := fun h => hu1_nAT (mem_union_left T (h ▸ hvA))
            have hvu2 : v ≠ u₂ := fun h => hu2_nAT (mem_union_left T (h ▸ hvA))
            have hnotL2 : ∀ u : Fin 13, u ∉ S → u ∉ T → v ≠ u → ({v, u} : Finset (Fin 13)) ∉ L.filter fun e => e.card = 2 :=
              fun u huS huT hvu hL2 => by
                have hdisjS : Disjoint ({v, u} : Finset (Fin 13)) S := disjoint_left.mpr fun x hx hxS => by
                  rcases mem_insert.mp hx with rfl | hx'
                  · exact hv_nS hxS
                  · exact huS ((mem_singleton.mp hx') ▸ hxS)
                have hinE := (mem_filter.mp hvC).2 {v, u}
                  (mem_filter.mpr ⟨(mem_filter.mp hL2).1, (mem_filter.mp hL2).2, mem_insert_self v {u}⟩) hdisjS
                exact huT (hNsubT v hvA ((SimpleGraph.mem_neighborFinset G v u).mpr ⟨hvu, hinE⟩))
            obtain ⟨e₁, he₁L, hve1, hu1e1⟩ := hcov v u₁ hvu1
            obtain ⟨e₂, he₂L, hve2, hu2e2⟩ := hcov v u₂ hvu2
            have he1_ge3 : 3 ≤ e₁.card := by
              have hge2 := hsize e₁ he₁L
              by_contra hlt; have he2 : e₁.card = 2 := by omega
              have heq : e₁ = {v, u₁} := (eq_of_subset_of_card_le
                (insert_subset hve1 (singleton_subset_iff.mpr hu1e1)) (by rw [card_pair hvu1, he2])).symm
              exact hnotL2 u₁ hu1_nS (fun h => hu1_nAT (mem_union_right A h)) hvu1
                (mem_filter.mpr ⟨heq ▸ he₁L, by rw [card_pair hvu1]⟩)
            have he2_ge3 : 3 ≤ e₂.card := by
              have hge2 := hsize e₂ he₂L
              by_contra hlt; have he2 : e₂.card = 2 := by omega
              have heq : e₂ = {v, u₂} := (eq_of_subset_of_card_le
                (insert_subset hve2 (singleton_subset_iff.mpr hu2e2)) (by rw [card_pair hvu2, he2])).symm
              exact hnotL2 u₂ hu2_nS (fun h => hu2_nAT (mem_union_right A h)) hvu2
                (mem_filter.mpr ⟨heq ▸ he₂L, by rw [card_pair hvu2]⟩)
            have he1_neA : e₁ ≠ A := fun h => hu1_nAT (mem_union_left T (h ▸ hu1e1))
            have he2_neA : e₂ ≠ A := fun h => hu2_nAT (mem_union_left T (h ▸ hu2e2))
            have he12 : e₁ = e₂ := by
              by_contra hne12
              have hsub : ({A, e₁, e₂} : Finset (Finset (Fin 13))) ⊆ L.filter fun b => 3 ≤ b.card ∧ v ∈ b :=
                insert_subset (mem_filter.mpr ⟨hAL, by omega, hvA⟩)
                  (insert_subset (mem_filter.mpr ⟨he₁L, he1_ge3, hve1⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨he₂L, he2_ge3, hve2⟩)))
              have hc := card_le_card hsub
              rw [card_insert_of_notMem (by simp [he1_neA.symm, he2_neA.symm]), card_pair hne12] at hc
              have := hdegL3 v hvA; omega
            have he1_eq_b12 : e₁ = b₁₂ := by
              by_contra hne
              have h2le : 2 ≤ (e₁ ∩ b₁₂).card := by
                have := card_le_card (insert_subset (mem_inter.mpr ⟨hu1e1, hu1b⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨he12 ▸ hu2e2, hu2b⟩)))
                rw [card_pair hu12] at this; exact this
              have := hlin e₁ he₁L b₁₂ hb₁₂L hne; omega
            exact he1_eq_b12 ▸ hve1
          have hb12_neA : b₁₂ ≠ A := fun h => hu1_nAT (mem_union_left T (h ▸ hu1b))
          have hsub : Cclean ⊆ b₁₂ ∩ A := fun v hv => mem_inter.mpr ⟨hclean_in_b12 v hv, (mem_filter.mp hv).1⟩
          have hc := card_le_card hsub
          have hlin1 := hlin b₁₂ hb₁₂L A hAL hb12_neA
          omega
  have hMcov : ∀ v ∈ A, v ∈ M.verts := fun v hv => by
    by_contra hnot
    have hpos : 0 < (A.filter fun u => u ∉ M.verts).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hnot⟩⟩
    omega
  exact subgraph_matching_to_finset E G (fun u v h => h.2) M hM A hMcov


-- Helper: Tutte matching for |A| = 5, |S| = 3, all deg >= 4, all clean (zero used L2 edges) and deg_L3 <= 2
set_option maxHeartbeats 800000 in
lemma tutte_r5_t0_match (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (S A : Finset (Fin 13)) (E : Finset (Finset (Fin 13)))
    (hEsub : E ⊆ L.filter fun e => e.card = 2)
    (hS3 : S.card = 3)
    (hAsub : A ⊆ univ \ S)
    (hA5 : A.card = 5)
    (hdegL3 : ∀ v ∈ A, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2)
    (hdeg4 : ∀ v ∈ A, 4 ≤ (E.filter fun e => v ∈ e).card)
    (hclean : ∀ v ∈ A, ∀ e ∈ L.filter fun e => e.card = 2 ∧ v ∈ e, Disjoint e S → e ∈ E) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ v ∈ A, ∃ e ∈ M, v ∈ e := by
  let G : SimpleGraph (Fin 13) := {
    Adj := fun u v => u ≠ v ∧ ({u, v} : Finset (Fin 13)) ∈ E
    symm := ⟨fun u v ⟨hne, hmem⟩ => ⟨hne.symm, by rw [pair_comm]; exact hmem⟩⟩
    loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩
  }
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (mem_filter.mp (hEsub he)).2
  have hGdeg : ∀ v : Fin 13, G.degree v = (E.filter fun e => v ∈ e).card := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun w _ => ({v, w} : Finset (Fin 13))) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hne, hmem⟩ := (SimpleGraph.mem_neighborFinset G v w).mp hw
      exact mem_filter.mpr ⟨hmem, mem_insert_self v {w}⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hne1 : v ≠ w₁ := ((SimpleGraph.mem_neighborFinset G v w₁).mp hw₁).1
      have hmem2 : w₁ ∈ ({v, w₂} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
      rcases mem_insert.mp hmem2 with h | h
      · exact absurd h.symm hne1
      · exact mem_singleton.mp h
    · intro e he
      obtain ⟨heE, hve⟩ := mem_filter.mp he
      have her1 : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, hE2 e heE]
      obtain ⟨w, hw⟩ := card_eq_one.mp her1
      have hw_mem : w ∈ e.erase v := hw ▸ mem_singleton_self w
      have hvw : v ≠ w := (mem_erase.mp hw_mem).1.symm
      have he_eq : e = {v, w} := (eq_of_subset_of_card_le
        (insert_subset hve (singleton_subset_iff.mpr (mem_erase.mp hw_mem).2))
        (by rw [card_pair hvw, hE2 e heE])).symm
      exact ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr ⟨hvw, he_eq ▸ heE⟩, he_eq.symm⟩
  obtain ⟨M, hM, huncov⟩ := tutte_cover_with_deficiency G A 0 fun T => by
    intro GT
    rw [add_zero]
    let bad : Finset GT.ConnectedComponent :=
      (univ : Finset GT.ConnectedComponent).filter
        (fun c => Odd c.supp.ncard ∧ ∀ x ∈ c.supp, x.1 ∈ A)
    have hr_eq : ({c ∈ GT.oddComponents | ∀ x ∈ c.supp, x.1 ∈ A}).ncard = bad.card := by
      rw [← Set.ncard_coe_finset bad]; congr 1; ext c; simp [bad, SimpleGraph.oddComponents]
    rw [hr_eq]
    by_contra hgt
    have hbad_ge : T.card + 1 ≤ bad.card := by omega
    have hge1 : ∀ c ∈ bad, 1 ≤ c.supp.ncard := fun c _ => by
      obtain ⟨x, hx⟩ := c.nonempty_supp
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
    have hsum_le_A : ∑ c ∈ bad, c.supp.ncard ≤ 5 := by
      let allC : Finset ((⊤ : G.Subgraph).deleteVerts (T : Set (Fin 13))).verts :=
        bad.biUnion fun c => c.supp.toFinset
      have hdisj : (bad : Set GT.ConnectedComponent).PairwiseDisjoint (fun c => c.supp.toFinset) :=
        fun c₁ _ c₂ _ hne => Set.disjoint_toFinset.mpr (SimpleGraph.pairwise_disjoint_supp_connectedComponent GT hne)
      have hcard_allC : allC.card = ∑ c ∈ bad, c.supp.ncard := by
        rw [card_biUnion hdisj]
        exact sum_congr rfl fun c _ => (Set.ncard_eq_toFinset_card' c.supp).symm
      have hle : allC.card ≤ A.card := by
        refine card_le_card_of_injOn (fun x => x.1) (fun x hx => ?_) (fun x₁ _ x₂ _ h => Subtype.ext h)
        obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp hc).2.2 x (Set.mem_toFinset.mp hxc)
      omega
    have hbad_le5 : bad.card ≤ 5 := by
      have : bad.card = ∑ _c ∈ bad, 1 := by simp
      have h2 : ∑ _c ∈ bad, 1 ≤ ∑ c ∈ bad, c.supp.ncard := sum_le_sum fun c hc => hge1 c hc
      omega
    have hcomp_deg : ∀ c ∈ bad, ∀ x ∈ c.supp, G.degree x.1 + 1 ≤ c.supp.ncard + T.card := fun c hc x hx => by
      let cVerts : Finset (Fin 13) := univ.filter fun v =>
        ∃ hv : v ∉ (T : Set (Fin 13)),
          (⟨v, ⟨trivial, hv⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (T : Set (Fin 13))).verts) ∈ c.supp
      have hcVerts_le : cVerts.card ≤ c.supp.ncard := by
        let f : {v : Fin 13 // v ∈ cVerts} → ↑c.supp := fun v =>
          let h := (mem_filter.mp v.2).2; ⟨⟨v.1, ⟨trivial, h.choose⟩⟩, h.choose_spec⟩
        have hinj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun z => z.1.1) hab)
        have h1 := Nat.card_le_card_of_injective f hinj
        rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h1; exact h1
      have hsub : insert x.1 (G.neighborFinset x.1) ⊆ cVerts ∪ T := fun v hv => by
        rw [mem_insert, SimpleGraph.mem_neighborFinset] at hv
        rw [mem_union]
        by_cases hvT : v ∈ T
        · exact Or.inr hvT
        · left; rw [mem_filter]; refine ⟨mem_univ _, hvT, ?_⟩
          rcases hv with rfl | hadj
          · exact hx
          · have hadjGT : GT.Adj x ⟨v, ⟨trivial, hvT⟩⟩ :=
              SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, x.2.2, by simp, hvT, hadj⟩)
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
            exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadjGT).symm).trans hx
      have hcard_ins : (insert x.1 (G.neighborFinset x.1)).card = G.degree x.1 + 1 := by
        rw [card_insert_of_notMem (G.notMem_neighborFinset_self x.1), SimpleGraph.card_neighborFinset_eq_degree]
      have hle := card_le_card hsub
      rw [hcard_ins] at hle
      have hun := card_union_le cVerts T
      omega
    have hsing_nb : ∀ c ∈ bad, c.supp.ncard = 1 → ∀ x ∈ c.supp, G.neighborFinset x.1 ⊆ T := fun c hc hc1 x hx v hv => by
      by_contra hvT
      have hadj : G.Adj x.1 v := (SimpleGraph.mem_neighborFinset G x.1 v).mp hv
      have hadjGT : GT.Adj x ⟨v, ⟨trivial, hvT⟩⟩ :=
        SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, x.2.2, by simp, hvT, hadj⟩)
      have hv_supp : (⟨v, ⟨trivial, hvT⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (T : Set (Fin 13))).verts) ∈ c.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
        exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadjGT).symm).trans hx
      have hne_xv : x ≠ ⟨v, ⟨trivial, hvT⟩⟩ := fun h => hadj.ne (congrArg Subtype.val h)
      have h2le : 2 ≤ c.supp.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        have := card_le_card (insert_subset (Set.mem_toFinset.mpr hx) (singleton_subset_iff.mpr (Set.mem_toFinset.mpr hv_supp)))
        rw [card_pair hne_xv] at this; exact this
      omega
    by_cases hT0 : T.card = 0
    · obtain ⟨c₀, hc₀⟩ := card_pos.mp (by omega : 0 < bad.card)
      have hc₀_le : c₀.supp.ncard ≤ 5 := by
        have := single_le_sum (fun c _ => Nat.zero_le (c.supp.ncard)) hc₀; omega
      have hc₀_ge5 : 5 ≤ c₀.supp.ncard := by
        obtain ⟨x, hx⟩ := c₀.nonempty_supp
        have h1 := hcomp_deg c₀ hc₀ x hx
        have h2 := hdeg4 x.1 ((mem_filter.mp hc₀).2.2 x hx)
        rw [hGdeg] at h1; omega
      have hc5 : c₀.supp.ncard = 5 := by omega
      -- C5 = A, T = ∅, so EVERY v ∈ A has G.neighborFinset v ⊆ A!
      let C5 : Finset (Fin 13) := c₀.supp.toFinset.image Subtype.val
      have hC5_card : C5.card = 5 := by
        rw [card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card', hc5]
      have hC5_sub : C5 ⊆ A := fun v hv => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hc₀).2.2 x (Set.mem_toFinset.mp hx)
      have hC5_eq : C5 = A := eq_of_subset_of_card_le hC5_sub (by rw [hC5_card, hA5])
      have hTempty : T = ∅ := card_eq_zero.mp hT0
      have hNsubA : ∀ v ∈ A, G.neighborFinset v ⊆ A := fun v hvA u hu => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (hC5_eq ▸ hvA)
        have huT : u ∉ (T : Set (Fin 13)) := by rw [hTempty]; simp
        have hadj : G.Adj x.1 u := (SimpleGraph.mem_neighborFinset G x.1 u).mp hu
        have hadjGT : GT.Adj x ⟨u, ⟨trivial, huT⟩⟩ :=
          SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, x.2.2, by simp, huT, hadj⟩)
        have hu_supp : (⟨u, ⟨trivial, huT⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (T : Set (Fin 13))).verts) ∈ c₀.supp := by
          have hx' : x ∈ c₀.supp := Set.mem_toFinset.mp hx
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx' ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadjGT).symm).trans hx'
        exact (mem_filter.mp hc₀).2.2 _ hu_supp
      -- Let R = (univ \ S) \ A: card = 13 - 3 - 5 = 5, disjoint from A and S!
      let R : Finset (Fin 13) := (univ \ S) \ A
      have hR5 : R.card = 5 := by
        have h1 : (univ \ S).card = 10 := by rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS3]
        rw [card_sdiff_of_subset hAsub, h1, hA5]
      -- For every v ∈ A, every u ∈ R is NOT L2-adjacent to v, so u is in some block of L3(v)!
      have hnoL2_R : ∀ v ∈ A, ∀ u ∈ R, ∃ b ∈ L.filter fun b => 3 ≤ b.card ∧ v ∈ b, u ∈ b := fun v hvA u huR => by
        have hu_nA : u ∉ A := (mem_sdiff.mp huR).2
        have hu_nS : u ∉ S := (mem_sdiff.mp (mem_sdiff.mp huR).1).2
        have hv_nS : v ∉ S := (mem_sdiff.mp (hAsub hvA)).2
        have hvu : v ≠ u := fun h => hu_nA (h ▸ hvA)
        obtain ⟨e, heL, hve, hue⟩ := hcov v u hvu
        have he_ge3 : 3 ≤ e.card := by
          have hge2 := hsize e heL
          by_contra hlt; have he2 : e.card = 2 := by omega
          have heq : e = {v, u} := (eq_of_subset_of_card_le
            (insert_subset hve (singleton_subset_iff.mpr hue)) (by rw [card_pair hvu, he2])).symm
          have hdisjS : Disjoint ({v, u} : Finset (Fin 13)) S := disjoint_left.mpr fun x hx hxS => by
            rcases mem_insert.mp hx with rfl | hx'
            · exact hv_nS hxS
            · exact hu_nS ((mem_singleton.mp hx') ▸ hxS)
          have hinE : ({v, u} : Finset (Fin 13)) ∈ E := hclean v hvA {v, u}
            (mem_filter.mpr ⟨heq ▸ heL, by rw [card_pair hvu], mem_insert_self v {u}⟩) hdisjS
          exact hu_nA (hNsubA v hvA ((SimpleGraph.mem_neighborFinset G v u).mpr ⟨hvu, hinE⟩))
        exact ⟨e, mem_filter.mpr ⟨heL, he_ge3, hve⟩, hue⟩
      -- Hence for every v ∈ A, some b_v ∈ L3(v) has 3 ≤ (b_v ∩ R).card (since |L3(v)| <= 2 and |R| = 5)!
      have hex_bv : ∀ v ∈ A, ∃ b ∈ L, v ∈ b ∧ 3 ≤ (b ∩ R).card := fun v hvA => by
        let Bv := L.filter fun b => 3 ≤ b.card ∧ v ∈ b
        by_contra hall; push Not at hall
        have hsub : R ⊆ Bv.biUnion fun b => b ∩ R := fun u huR => by
          obtain ⟨b, hb, hub⟩ := hnoL2_R v hvA u huR
          exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hub, huR⟩⟩
        have hc1 : R.card ≤ ∑ b ∈ Bv, (b ∩ R).card := (card_le_card hsub).trans card_biUnion_le
        have hc2 : ∑ b ∈ Bv, (b ∩ R).card ≤ ∑ _b ∈ Bv, 2 :=
          sum_le_sum fun b hb => by have := hall b (mem_filter.mp hb).1 (mem_filter.mp hb).2.2; omega
        have hBv2 : Bv.card ≤ 2 := hdegL3 v hvA
        simp only [sum_const, smul_eq_mul] at hc2
        omega
      let bv : Fin 13 → Finset (Fin 13) := fun v => if h : v ∈ A then (hex_bv v h).choose else ∅
      have hbv_spec : ∀ v ∈ A, bv v ∈ L ∧ v ∈ bv v ∧ 3 ≤ (bv v ∩ R).card := fun v hv => by
        dsimp only [bv]; rw [dif_pos hv]; exact (hex_bv v hv).choose_spec
      -- For v₁ ≠ v₂ ∈ A, bv v₁ ≠ bv v₂ (otherwise |bv v₁| >= 2 + 3 = 5 > 4)!
      have hbv_inj : ∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ≠ v₂ → bv v₁ ≠ bv v₂ := fun v₁ hv1 v₂ hv2 hne heq => by
        obtain ⟨hbL, hv1b, h3R⟩ := hbv_spec v₁ hv1
        have hv2b : v₂ ∈ bv v₁ := heq ▸ (hbv_spec v₂ hv2).2.1
        have hdisj_pair : Disjoint ({v₁, v₂} : Finset (Fin 13)) (bv v₁ ∩ R) := disjoint_left.mpr fun x hx1 hx2 => by
          have hxR : x ∈ R := (mem_inter.mp hx2).2
          rcases mem_insert.mp hx1 with rfl | hx'
          · exact (mem_sdiff.mp hxR).2 hv1
          · exact (mem_sdiff.mp hxR).2 ((mem_singleton.mp hx') ▸ hv2)
        have hsub : ({v₁, v₂} : Finset (Fin 13)) ∪ (bv v₁ ∩ R) ⊆ bv v₁ :=
          union_subset (insert_subset hv1b (singleton_subset_iff.mpr hv2b)) inter_subset_left
        have hc := card_le_card hsub
        rw [card_union_of_disjoint hdisj_pair, card_pair hne] at hc
        have := hb4 (bv v₁) hbL; omega
      -- Now count 2-subsets of R covered by (bv v ∩ R).powersetCard 2: pairwise disjoint, 5 * 3 = 15 <= 10!
      have hpw : (A : Set (Fin 13)).PairwiseDisjoint fun v => (bv v ∩ R).powersetCard 2 :=
        fun v₁ hv1 v₂ hv2 hne => disjoint_left.mpr fun p hp1 hp2 => by
          obtain ⟨hp1sub, hp1c⟩ := mem_powersetCard.mp hp1
          obtain ⟨hp2sub, _⟩ := mem_powersetCard.mp hp2
          have hpsub : p ⊆ bv v₁ ∩ bv v₂ := fun x hx =>
            mem_inter.mpr ⟨(mem_inter.mp (hp1sub hx)).1, (mem_inter.mp (hp2sub hx)).1⟩
          have hc := card_le_card hpsub
          have hlin1 := hlin (bv v₁) (hbv_spec v₁ hv1).1 (bv v₂) (hbv_spec v₂ hv2).1 (hbv_inj v₁ hv1 v₂ hv2 hne)
          omega
      have hsub_P2 : A.biUnion (fun v => (bv v ∩ R).powersetCard 2) ⊆ R.powersetCard 2 :=
        biUnion_subset.mpr fun v _ p hp =>
          mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans inter_subset_right, (mem_powersetCard.mp hp).2⟩
      have hcard_le : (A.biUnion fun v => (bv v ∩ R).powersetCard 2).card ≤ (R.powersetCard 2).card :=
        card_le_card hsub_P2
      rw [card_biUnion hpw, card_powersetCard, hR5] at hcard_le
      have hsum_ge : 15 ≤ ∑ v ∈ A, ((bv v ∩ R).powersetCard 2).card := by
        calc 15 = ∑ _v ∈ A, 3 := by simp [hA5]
          _ ≤ ∑ v ∈ A, ((bv v ∩ R).powersetCard 2).card := sum_le_sum fun v hv => by
              rw [card_powersetCard]
              have h3 := (hbv_spec v hv).2.2
              have hch : Nat.choose 3 2 ≤ Nat.choose (bv v ∩ R).card 2 := Nat.choose_le_choose 2 h3
              have hch32 : Nat.choose 3 2 = 3 := by decide
              omega
      have hch52 : Nat.choose 5 2 = 10 := by decide
      omega
    · by_cases hTle3 : T.card ≤ 3
      · -- 1 <= T.card <= 3, bad.card >= T.card + 1 >= 2, sum <= 5, all odd => some c₀ has size 1!
        have hex1 : ∃ c₀ ∈ bad, c₀.supp.ncard = 1 := by
          by_contra hall; push Not at hall
          have hge3 : ∀ c ∈ bad, 3 ≤ c.supp.ncard := fun c hc => by
            obtain ⟨m, hm⟩ := (mem_filter.mp hc).2.1; have := hall c hc; omega
          have h1 : 3 * bad.card ≤ ∑ c ∈ bad, c.supp.ncard := by
            calc 3 * bad.card = ∑ _c ∈ bad, 3 := by simp [mul_comm]
              _ ≤ ∑ c ∈ bad, c.supp.ncard := sum_le_sum hge3
          omega
        obtain ⟨c₀, hc₀, hc₀1⟩ := hex1
        obtain ⟨x, hx⟩ := c₀.nonempty_supp
        have h1 := hcomp_deg c₀ hc₀ x hx
        have h2 := hdeg4 x.1 ((mem_filter.mp hc₀).2.2 x hx)
        rw [hGdeg] at h1; omega
      · -- T.card = 4, bad.card = 5, all 5 components are singletons covering A => A is L2-independent!
        have hT4 : T.card = 4 := by omega
        have hbad5 : bad.card = 5 := by omega
        have hall1 : ∀ c ∈ bad, c.supp.ncard = 1 := fun c hc => by
          by_contra hne1
          have hc2 : 2 ≤ c.supp.ncard := by have := hge1 c hc; omega
          have hrest : bad.card - 1 ≤ ∑ c' ∈ bad.erase c, c'.supp.ncard := by
            calc bad.card - 1 = (bad.erase c).card := (card_erase_of_mem hc).symm
              _ = ∑ _c' ∈ bad.erase c, 1 := by simp
              _ ≤ ∑ c' ∈ bad.erase c, c'.supp.ncard := sum_le_sum fun c' hc' => hge1 c' (mem_of_mem_erase hc')
          have hsp : ∑ c' ∈ bad, c'.supp.ncard = c.supp.ncard + ∑ c' ∈ bad.erase c, c'.supp.ncard :=
            (add_sum_erase _ _ hc).symm
          omega
        let Cbad : Finset (Fin 13) := bad.biUnion fun c => c.supp.toFinset.image Subtype.val
        have hCbad_card : Cbad.card = 5 := by
          have hpw : (bad : Set GT.ConnectedComponent).PairwiseDisjoint (fun c => c.supp.toFinset.image Subtype.val) :=
            fun c₁ _ c₂ _ hne => disjoint_left.mpr fun v hv1 hv2 => by
              obtain ⟨x₁, hx1, rfl⟩ := mem_image.mp hv1
              obtain ⟨x₂, hx2, heq⟩ := mem_image.mp hv2
              have hx_eq : x₁ = x₂ := Subtype.ext heq.symm
              exact Set.disjoint_left.mp (SimpleGraph.pairwise_disjoint_supp_connectedComponent GT hne)
                (Set.mem_toFinset.mp hx1) (hx_eq ▸ Set.mem_toFinset.mp hx2)
          rw [card_biUnion hpw]
          calc ∑ c ∈ bad, (c.supp.toFinset.image Subtype.val).card
              = ∑ _c ∈ bad, 1 := sum_congr rfl fun c hc => by
                  rw [card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card', hall1 c hc]
            _ = bad.card := by simp
            _ = 5 := hbad5
        have hCbad_sub : Cbad ⊆ A := biUnion_subset.mpr fun c hc v hv => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
          exact (mem_filter.mp hc).2.2 x (Set.mem_toFinset.mp hx)
        have hCbad_eq : Cbad = A := eq_of_subset_of_card_le hCbad_sub (by rw [hCbad_card, hA5])
        have hAT_disj : Disjoint A T := disjoint_left.mpr fun v hvA hvT => by
          obtain ⟨c, hc, hvc⟩ := mem_biUnion.mp (hCbad_eq ▸ hvA)
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hvc
          exact x.2.2 hvT
        have hNsubT : ∀ v ∈ A, G.neighborFinset v ⊆ T := fun v hvA => by
          obtain ⟨c, hc, hvc⟩ := mem_biUnion.mp (hCbad_eq ▸ hvA)
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hvc
          exact hsing_nb c hc (hall1 c hc) x (Set.mem_toFinset.mp hx)
        have hindepA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ({u, v} : Finset (Fin 13)) ∉ L.filter fun e => e.card = 2 := by
          intro u huA v hvA huv hL2
          have hdisjS : Disjoint ({u, v} : Finset (Fin 13)) S := disjoint_left.mpr fun x hx hxS => by
            rcases mem_insert.mp hx with rfl | hx'
            · exact (mem_sdiff.mp (hAsub huA)).2 hxS
            · exact (mem_sdiff.mp (hAsub hvA)).2 ((mem_singleton.mp hx') ▸ hxS)
          have hinE := hclean u huA {u, v}
            (mem_filter.mpr ⟨(mem_filter.mp hL2).1, (mem_filter.mp hL2).2, mem_insert_self u {v}⟩) hdisjS
          exact disjoint_left.mp hAT_disj hvA (hNsubT u huA ((SimpleGraph.mem_neighborFinset G u v).mpr ⟨huv, hinE⟩))
        -- Pick any v₀ ∈ A; A.erase v₀ has size 4 and is L2-independent => A.erase v₀ ∈ L (4-block)!
        obtain ⟨v₀, hv₀A⟩ := card_pos.mp (by omega : 0 < A.card)
        have hA4_card : (A.erase v₀).card = 4 := by rw [card_erase_of_mem hv₀A, hA5]
        have hA4_L : A.erase v₀ ∈ L := indep4_is_block4 L hlin hcov hb4 (A.erase v₀) hA4_card
          (fun v hv => hdegL3 v (mem_of_mem_erase hv))
          (fun u hu v hv => hindepA u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
        -- Now v₀ shares a distinct L3-block with each of the 4 vertices in A.erase v₀, contradicting d_L3(v₀) <= 2!
        let B0 := L.filter fun b => 3 ≤ b.card ∧ v₀ ∈ b
        have hmap : ∀ u ∈ A.erase v₀, ∃ b ∈ B0, u ∈ b := fun u hu => by
          have hv₀u : v₀ ≠ u := (mem_erase.mp hu).1.symm
          obtain ⟨e, heL, hv₀e, hue⟩ := hcov v₀ u hv₀u
          have he_ge3 : 3 ≤ e.card := by
            have hge2 := hsize e heL
            by_contra hlt; have he2 : e.card = 2 := by omega
            have heq : e = {v₀, u} := (eq_of_subset_of_card_le
              (insert_subset hv₀e (singleton_subset_iff.mpr hue)) (by rw [card_pair hv₀u, he2])).symm
            exact hindepA v₀ hv₀A u (mem_of_mem_erase hu) hv₀u
              (mem_filter.mpr ⟨heq ▸ heL, by rw [card_pair hv₀u]⟩)
          exact ⟨e, mem_filter.mpr ⟨heL, he_ge3, hv₀e⟩, hue⟩
        let f : {u : Fin 13 // u ∈ A.erase v₀} → B0 := fun u => ⟨(hmap u.1 u.2).choose, (hmap u.1 u.2).choose_spec.1⟩
        have hfinj : Function.Injective f := fun x y hxy => by
          by_contra hne
          have hne1 : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
          set b := (f x).1
          have hbL : b ∈ L := (mem_filter.mp (f x).2).1
          have hv₀b : v₀ ∈ b := (mem_filter.mp (f x).2).2.2
          have hne_b : b ≠ A.erase v₀ := fun h => (mem_erase.mp (h ▸ hv₀b)).1 rfl
          have hxb : x.1 ∈ b := (hmap x.1 x.2).choose_spec.2
          have hyb : y.1 ∈ b := by
            have hy := (hmap y.1 y.2).choose_spec.2
            have hEq : (f y).1 = b := congrArg Subtype.val hxy.symm
            exact hEq ▸ hy
          have h2le : 2 ≤ (b ∩ A.erase v₀).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨hxb, x.2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyb, y.2⟩)))
            rw [card_pair hne1] at this; exact this
          have := hlin b hbL (A.erase v₀) hA4_L hne_b; omega
        have hle := Fintype.card_le_of_injective f hfinj
        rw [Fintype.card_coe, Fintype.card_coe, hA4_card] at hle
        have hB0_le2 : B0.card ≤ 2 := hdegL3 v₀ hv₀A
        omega
  have hMcov : ∀ v ∈ A, v ∈ M.verts := fun v hv => by
    by_contra hnot
    have hpos : 0 < (A.filter fun u => u ∉ M.verts).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hnot⟩⟩
    omega
  exact subgraph_matching_to_finset E G (fun u v h => h.2) M hM A hMcov

-- Helper: Tutte-augmented dynamic-future precover builder!
-- Supports 4 matching engines at each step t:
--   (1) staircase_matching (standard dynamic-future bound)
--   (2) w11_match (S.card = 11, all v in A t have avail - min(prev_free, pastA) >= 1)
--   (3) tutte_r4_match (S.card <= 4, (A t).card = 4, all degL3 <= 2, all score >= 2, >=3 score >= 3, >=3 pastA == 0)
--   (4) tutte_r5_t0_match (S.card = 3, (A t).card = 5, all degL3 <= 2, all score >= 4, all pastA == 0)
set_option maxHeartbeats 1200000 in
lemma build_precover_dynamic_future_tutte (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {k m : ℕ} (S : Fin k → Finset (Fin 13))
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → Finset (Fin 13))
    (hA_disjS : ∀ t : Fin m, ∀ v ∈ A t, v ∉ S (cols t))
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (hstep_ok : ∀ t : Fin m,
      let pastA (v : Fin 13) : ℕ :=
        need v - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
      let loss (v : Fin 13) : ℕ :=
        min (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card (pastA v)
      let av (v : Fin 13) : ℕ :=
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card
      (∃ (r : ℕ) (f : Fin r → Fin 13),
        Function.Injective f ∧ A t = Finset.univ.image f ∧
        ∀ i : Fin r, (i.1 + 1) + loss (f i) ≤ av (f i)) ∨
      ((S (cols t)).card = 11 ∧ ∀ v ∈ A t, 1 + loss v ≤ av v) ∨
      ((S (cols t)).card ≤ 4 ∧ (A t).card = 4 ∧
        (∀ v ∈ A t, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2) ∧
        (∀ v ∈ A t, 2 + loss v ≤ av v) ∧
        (3 ≤ ((A t).filter fun v => 3 + loss v ≤ av v).card) ∧
        (3 ≤ ((A t).filter fun v => pastA v = 0).card)) ∨
      ((S (cols t)).card = 3 ∧ (A t).card = 5 ∧
        (∀ v ∈ A t, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2) ∧
        (∀ v ∈ A t, 4 + loss v ≤ av v) ∧
        (∀ v ∈ A t, pastA v = 0))) :
    ∃ N0 : Fin k → Finset (Finset (Fin 13)),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ M : Fin s → Finset (Finset (Fin 13)),
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion M).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcovM⟩ := hstep m le_rfl
    let N0 : Fin k → Finset (Finset (Fin 13)) := fun c =>
      if h : ∃ i : Fin m, cols i = c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m, N0 (cols i) = M i := fun i => by
      have hex : ∃ j : Fin m, cols j = cols i := ⟨i, rfl⟩
      simp only [N0, dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : Finset.univ.biUnion N0 = Finset.univ.biUnion M := by
      ext e; simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc⟩; dsimp only [N0] at hc; split_ifs at hc with hex
        · exact ⟨hex.choose, hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i, hi⟩; exact ⟨cols i, by rw [hN0_eq i]; exact hi⟩
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N0]; split_ifs with hex; exact hsub hex.choose; exact empty_subset _
    · intro c; dsimp only [N0]; split_ifs with hex; exact hmatch hex.choose; exact fun _ h => absurd h (notMem_empty _)
    · intro c e he; dsimp only [N0] at he; split_ifs at he with hex
      · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne; dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq => hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro v; rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m => m ≤ t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t ht; have := (mem_filter.mp ht).2.1; omega
      have hc := hcovM v; rw [h0, Nat.sub_zero] at hc; exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => ?_⟩
    have hfilt : (Finset.univ.filter fun t' : Fin m => 0 ≤ t'.1 ∧ v ∈ A t') =
        (Finset.univ.filter fun t' : Fin m => v ∈ A t') := by ext t'; simp
    rw [hfilt]; have := hneed v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcovM⟩ := ih (Nat.le_of_succ_le hsm)
    let t : Fin m := ⟨s, hsm⟩
    let usedE : Finset (Finset (Fin 13)) := Finset.univ.biUnion M
    let mdegPrev : Fin 13 → ℕ := fun v =>
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let futA : Fin 13 → ℕ := fun v =>
      (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
    let AtDyn : Finset (Fin 13) := (A t).filter fun v => mdegPrev v < need v - futA v
    let E : Finset (Finset (Fin 13)) := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEsub : E ⊆ L2 := (filter_subset _ _).trans sdiff_subset
    have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (mem_filter.mp (hEsub he)).2
    have hEdisjS : ∀ e ∈ E, Disjoint e (S (cols t)) := fun e he => (mem_filter.mp he).2
    have hEdisjU : Disjoint E usedE := disjoint_left.mpr fun e he => (mem_sdiff.mp (mem_filter.mp he).1).2
    -- mdegPrev v <= min(prev_free, pastA v) for every v ∈ AtDyn!
    have hmdeg_le_pf : ∀ v : Fin 13, mdegPrev v ≤
        (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card := fun v => by
      have hex_i : ∀ e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE,
          ∃ i : Fin s, e ∈ M i ∧ v ∉ S (cols ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hsm)⟩) := by
        intro e he
        obtain ⟨heL, heU⟩ := mem_inter.mp he
        obtain ⟨i, _, hei⟩ := mem_biUnion.mp heU
        exact ⟨i, hei, fun hvS => disjoint_left.mp (hdisjS i e hei) (mem_filter.mp heL).2.2 hvS⟩
      let g : {e : Finset (Fin 13) // e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE} →
          {t' : Fin m // t' ∈ Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')} :=
        fun x =>
          let i := (hex_i x.1 x.2).choose
          ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hsm)⟩,
            mem_filter.mpr ⟨mem_univ _, i.2, (hex_i x.1 x.2).choose_spec.2⟩⟩
      have hginj : Function.Injective g := fun x y hxy => by
        apply Subtype.ext
        set ix := (hex_i x.1 x.2).choose
        set iy := (hex_i y.1 y.2).choose
        have hi_eq : ix = iy := Fin.ext (Fin.mk.inj (congrArg Subtype.val hxy))
        have hxm : x.1 ∈ M ix := (hex_i x.1 x.2).choose_spec.1
        have hym : y.1 ∈ M ix := hi_eq ▸ (hex_i y.1 y.2).choose_spec.1
        by_contra hne
        exact disjoint_left.mp (hmatch ix x.1 hxm y.1 hym hne)
          (mem_filter.mp (mem_inter.mp x.2).1).2.2 (mem_filter.mp (mem_inter.mp y.2).1).2.2
      have hle := Fintype.card_le_of_injective g hginj
      rw [Fintype.card_coe, Fintype.card_coe] at hle; exact hle
    have hmdeg_le_past : ∀ v ∈ AtDyn, mdegPrev v ≤ need v - 1 - futA v := fun v hv => by
      have := (mem_filter.mp hv).2; omega
    have hdegE_ge : ∀ v ∈ AtDyn,
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card -
        min (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card (need v - 1 - futA v) ≤
        (E.filter fun e => v ∈ e).card := fun v hv => by
      have hmin : mdegPrev v ≤
          min (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card (need v - 1 - futA v) :=
        le_min (hmdeg_le_pf v) (hmdeg_le_past v hv)
      let AvSet := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))
      have hsub_u : AvSet ⊆ (E.filter fun e => v ∈ e) ∪ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) := fun e he => by
        obtain ⟨heLv, hdisj⟩ := mem_filter.mp he
        obtain ⟨heL, he2, hve⟩ := mem_filter.mp heLv
        by_cases heU : e ∈ usedE
        · exact mem_union_right _ (mem_inter.mpr ⟨heLv, heU⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, he2⟩, heU⟩, hdisj⟩, hve⟩)
      have hc := (card_le_card hsub_u).trans (card_union_le _ _)
      dsimp only [AvSet, mdegPrev] at hc hmin ⊢
      omega
    -- Construct matching Mt ⊆ E covering AtDyn using one of the 4 engines!
    have hex_Mt : ∃ Mt ⊆ E, (∀ e₁ ∈ Mt, ∀ e₂ ∈ Mt, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ v ∈ AtDyn, ∃ e ∈ Mt, v ∈ e := by
      rcases hstep_ok t with ⟨r, f, hfinj, hAeq, hdeg⟩ | ⟨hS11, hdeg1⟩ | ⟨hS4, hA4, hdegL3, hdeg2, hdeg3, hpast0⟩ | ⟨hS3, hA5, hdegL3, hdeg4, hpast0⟩
      · -- Engine 1: staircase_matching on AtDyn via exists_staircase_enum
        have hstair_cond : ∀ b : ℕ, (AtDyn.filter fun v => (E.filter fun e => v ∈ e).card ≤ b).card ≤ b := fun b => by
          have hsub : AtDyn.filter (fun v => (E.filter fun e => v ∈ e).card ≤ b) ⊆
              (univ.filter fun i : Fin r => i.1 < b).image f := fun v hv => by
            obtain ⟨hvDyn, hdeg_le⟩ := mem_filter.mp hv
            have hvA : v ∈ A t := (mem_filter.mp hvDyn).1
            obtain ⟨i, _, rfl⟩ := mem_image.mp (hAeq ▸ hvA)
            refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            have h1 := hdeg i
            have h2 := hdegE_ge (f i) hvDyn
            dsimp only at h1
            dsimp only [futA] at h2
            omega
          have hc1 := card_le_card hsub
          have hc2 : ((univ.filter fun i : Fin r => i.1 < b).image f).card ≤ (univ.filter fun i : Fin r => i.1 < b).card :=
            card_image_le
          have hc3 : (univ.filter fun i : Fin r => i.1 < b).card ≤ b := by
            let g : {i : Fin r // i ∈ univ.filter fun i : Fin r => i.1 < b} → Fin b :=
              fun x => ⟨x.1.1, (mem_filter.mp x.2).2⟩
            have hginj : Function.Injective g := fun x y hxy =>
              Subtype.ext (Fin.ext (Fin.mk.inj hxy))
            have hle := Fintype.card_le_of_injective g hginj
            rw [Fintype.card_coe, Fintype.card_fin] at hle; exact hle
          omega
        obtain ⟨r', g, hginj, hAtEq, hgs⟩ := exists_staircase_enum AtDyn (fun v => (E.filter fun e => v ∈ e).card) hstair_cond
        obtain ⟨Mt, hMtE, hMtmatch, hMtcov⟩ := staircase_matching E hE2 r' g hginj hgs
        exact ⟨Mt, hMtE, hMtmatch, fun v hv => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp (hAtEq ▸ hv); exact hMtcov i⟩
      · -- Engine 2: w11_match
        refine w11_match E (S (cols t)) AtDyn hE2 hEdisjS hS11
          (fun v hv => mem_sdiff.mpr ⟨mem_univ v, hA_disjS t v (mem_filter.mp hv).1⟩)
          (fun v hv => by
            have h1 := hdeg1 v (mem_filter.mp hv).1
            have h2 := hdegE_ge v hv
            dsimp only at h1
            dsimp only [futA] at h2; omega)
      · -- Engine 3: tutte_r4_match (or staircase_matching if AtDyn.card <= 3!)
        have hsc2 : ∀ v ∈ AtDyn, 2 ≤ (E.filter fun e => v ∈ e).card := fun v hv => by
          have h1 := hdeg2 v (mem_filter.mp hv).1; have h2 := hdegE_ge v hv; dsimp only at h1; dsimp only [futA] at h2; omega
        have hsc3 : ∀ v ∈ AtDyn, 3 + min (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card (need v - 1 - futA v) ≤
            ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card →
            3 ≤ (E.filter fun e => v ∈ e).card := fun v hv h1 => by
          have h2 := hdegE_ge v hv; dsimp only [futA] at h1 h2; omega
        by_cases hfull : AtDyn.card = 4
        · have hAtEq : AtDyn = A t := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          have hdeg3E : 3 ≤ (AtDyn.filter fun v => 3 ≤ (E.filter fun e => v ∈ e).card).card := by
            have hsub : ((A t).filter fun v => 3 + min (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card
                (need v - 1 - futA v) ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card) ⊆
                AtDyn.filter fun v => 3 ≤ (E.filter fun e => v ∈ e).card := fun v hv => by
              have hvDyn : v ∈ AtDyn := hAtEq ▸ (mem_filter.mp hv).1
              exact mem_filter.mpr ⟨hvDyn, hsc3 v hvDyn (mem_filter.mp hv).2⟩
            exact hdeg3.trans (card_le_card hsub)
          have hcleanE : 3 ≤ (AtDyn.filter fun v => ∀ e ∈ L.filter fun e => e.card = 2 ∧ v ∈ e, Disjoint e (S (cols t)) → e ∈ E).card := by
            have hsub : ((A t).filter fun v => need v - 1 - futA v = 0) ⊆
                AtDyn.filter fun v => ∀ e ∈ L.filter fun e => e.card = 2 ∧ v ∈ e, Disjoint e (S (cols t)) → e ∈ E := fun v hv => by
              have hvDyn : v ∈ AtDyn := hAtEq ▸ (mem_filter.mp hv).1
              have hmp0 : mdegPrev v = 0 := by have := hmdeg_le_past v hvDyn; have := (mem_filter.mp hv).2; omega
              refine mem_filter.mpr ⟨hvDyn, fun e heL2 hdisj => ?_⟩
              have heNotU : e ∉ usedE := fun heU => by
                have hpos : 0 < mdegPrev v := card_pos.mpr ⟨e, mem_inter.mpr ⟨heL2, heU⟩⟩; omega
              exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2.1⟩, heNotU⟩, hdisj⟩
            exact hpast0.trans (card_le_card hsub)
          exact tutte_r4_match L hsize hlin hcov hb4 (S (cols t)) AtDyn E hEsub hS4
            (fun v hv => mem_sdiff.mpr ⟨mem_univ v, hA_disjS t v (mem_filter.mp hv).1⟩)
            hfull (fun v hv => hdegL3 v (mem_filter.mp hv).1) hsc2 hdeg3E hcleanE
        · have hlt4 : AtDyn.card ≤ 3 := by
            have hleA : AtDyn.card ≤ (A t).card := card_le_card (filter_subset _ (A t))
            omega
          have hstair_cond : ∀ b : ℕ, (AtDyn.filter fun v => (E.filter fun e => v ∈ e).card ≤ b).card ≤ b := fun b => by
            by_cases hb0 : b = 0
            · subst hb0
              have : (AtDyn.filter fun v => (E.filter fun e => v ∈ e).card ≤ 0).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro v hv; have := hsc2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              omega
            · by_cases hb1 : b = 1
              · subst hb1
                have : (AtDyn.filter fun v => (E.filter fun e => v ∈ e).card ≤ 1).card = 0 := by
                  rw [card_eq_zero, eq_empty_iff_forall_notMem]
                  intro v hv; have := hsc2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
                omega
              · by_cases hb2 : b = 2
                · subst hb2
                  let Good3 := (A t).filter fun v => 3 + min (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card
                      (need v - 1 - futA v) ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card
                  have hG3 : 3 ≤ Good3.card := by dsimp only [Good3, futA]; exact hdeg3
                  have hGood3_sub : Good3 ⊆ A t := filter_subset _ _
                  have hG3_le : Good3.card ≤ (A t).card := card_le_card hGood3_sub
                  have hsub : AtDyn.filter (fun v => (E.filter fun e => v ∈ e).card ≤ 2) ⊆ A t \ Good3 := fun v hv => by
                    refine mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1, fun hG => ?_⟩
                    have h3 := hsc3 v (mem_filter.mp hv).1 (mem_filter.mp hG).2
                    have hle2 := (mem_filter.mp hv).2; omega
                  have hc := card_le_card hsub
                  rw [card_sdiff_of_subset hGood3_sub] at hc; omega
                · have := card_le_card (filter_subset (fun v => (E.filter fun e => v ∈ e).card ≤ b) AtDyn); omega
          obtain ⟨r', f, hfinj, hAtEq, hfs⟩ := exists_staircase_enum AtDyn (fun v => (E.filter fun e => v ∈ e).card) hstair_cond
          obtain ⟨Mt, hMtE, hMtmatch, hMtcov⟩ := staircase_matching E hE2 r' f hfinj hfs
          exact ⟨Mt, hMtE, hMtmatch, fun v hv => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp (hAtEq ▸ hv); exact hMtcov i⟩
      · -- Engine 4: tutte_r5_t0_match (or staircase_matching if AtDyn.card <= 4!)
        have hsc4 : ∀ v ∈ AtDyn, 4 ≤ (E.filter fun e => v ∈ e).card := fun v hv => by
          have h1 := hdeg4 v (mem_filter.mp hv).1; have h2 := hdegE_ge v hv; dsimp only at h1; dsimp only [futA] at h2; omega
        by_cases hfull : AtDyn.card = 5
        · have hcleanE : ∀ v ∈ AtDyn, ∀ e ∈ L.filter fun e => e.card = 2 ∧ v ∈ e, Disjoint e (S (cols t)) → e ∈ E := fun v hv e heL2 hdisj => by
            have hmp0 : mdegPrev v = 0 := by
              have h1 := hmdeg_le_past v hv; have h2 := hpast0 v (mem_filter.mp hv).1
              dsimp only [futA] at h1; dsimp only at h2; omega
            have heNotU : e ∉ usedE := fun heU => by
              have hpos : 0 < mdegPrev v := card_pos.mpr ⟨e, mem_inter.mpr ⟨heL2, heU⟩⟩; omega
            exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2.1⟩, heNotU⟩, hdisj⟩
          exact tutte_r5_t0_match L hsize hlin hcov hb4 (S (cols t)) AtDyn E hEsub hS3
            (fun v hv => mem_sdiff.mpr ⟨mem_univ v, hA_disjS t v (mem_filter.mp hv).1⟩)
            hfull (fun v hv => hdegL3 v (mem_filter.mp hv).1) hsc4 hcleanE
        · have hlt5 : AtDyn.card ≤ 4 := by
            have hleA : AtDyn.card ≤ (A t).card := card_le_card (filter_subset _ (A t))
            omega
          have hstair_cond : ∀ b : ℕ, (AtDyn.filter fun v => (E.filter fun e => v ∈ e).card ≤ b).card ≤ b := fun b => by
            by_cases hb3 : b ≤ 3
            · have : (AtDyn.filter fun v => (E.filter fun e => v ∈ e).card ≤ b).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro v hv; have := hsc4 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              omega
            · have := card_le_card (filter_subset (fun v => (E.filter fun e => v ∈ e).card ≤ b) AtDyn); omega
          obtain ⟨r', f, hfinj, hAtEq, hfs⟩ := exists_staircase_enum AtDyn (fun v => (E.filter fun e => v ∈ e).card) hstair_cond
          obtain ⟨Mt, hMtE, hMtmatch, hMtcov⟩ := staircase_matching E hE2 r' f hfinj hfs
          exact ⟨Mt, hMtE, hMtmatch, fun v hv => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp (hAtEq ▸ hv); exact hMtcov i⟩
    obtain ⟨Mt, hMtE, hMtmatch, hMtcov⟩ := hex_Mt
    let M' : Fin (s + 1) → Finset (Finset (Fin 13)) := fun i =>
      if hi : i.1 < s then M ⟨i.1, hi⟩ else Mt
    have hbi' : Finset.univ.biUnion M' = usedE ∪ Mt := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨i, hi⟩; dsimp only [M'] at hi; split_ifs at hi with hlt
        · exact Or.inl (mem_biUnion.mpr ⟨⟨i.1, hlt⟩, mem_univ _, hi⟩)
        · exact Or.inr hi
      · rintro (hU | hMt)
        · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
          exact ⟨⟨i.1, by omega⟩, by dsimp only [M']; rw [dif_pos i.2]; exact hi⟩
        · exact ⟨⟨s, by omega⟩, by dsimp only [M']; rw [dif_neg (lt_irrefl s)]; exact hMt⟩
    refine ⟨M', ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [M']; split_ifs with hlt; exact hsub ⟨i.1, hlt⟩; exact hMtE.trans hEsub
    · intro i; dsimp only [M']; split_ifs with hlt; exact hmatch ⟨i.1, hlt⟩; exact hMtmatch
    · intro i e he; dsimp only [M'] at he; split_ifs at he with hlt
      · exact hdisjS ⟨i.1, hlt⟩ e he
      · have his : i.1 = s := by omega
        have hcol : cols ⟨i.1, lt_of_lt_of_le i.2 hsm⟩ = cols t := congrArg cols (Fin.ext his)
        rw [hcol]; exact hEdisjS e (hMtE he)
    · intro i j hij; dsimp only [M']; split_ifs with hi hj hj
      · exact hpdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_left.mpr fun e hei heMt => disjoint_left.mp hEdisjU (hMtE heMt) (mem_biUnion.mpr ⟨⟨i.1, hi⟩, mem_univ _, hei⟩)
      · exact disjoint_left.mpr fun e heMt hej => disjoint_left.mp hEdisjU (hMtE heMt) (mem_biUnion.mpr ⟨⟨j.1, hj⟩, mem_univ _, hej⟩)
      · exfalso; exact hij (Fin.ext (by omega))
    · intro v
      rw [hbi']
      have hdisj_v : Disjoint ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Mt) :=
        disjoint_left.mpr fun e h1 h2 => disjoint_left.mp hEdisjU (hMtE (mem_inter.mp h2).2) (mem_inter.mp h1).2
      have hinter_eq : (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Mt) =
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) ∪
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Mt) := inter_union_distrib_left _ _ _
      rw [hinter_eq, card_union_of_disjoint hdisj_v]
      have hfut_eq : (Finset.univ.filter fun t' : Fin m => s + 1 ≤ t'.1 ∧ v ∈ A t') =
          (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
        ext t'; simp only [mem_filter, mem_univ, true_and]; dsimp only [t]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      rw [hfut_eq]
      by_cases hvA : v ∈ A t
      · by_cases hvDyn : v ∈ AtDyn
        · obtain ⟨e, heMt, hve⟩ := hMtcov v hvDyn
          have heL2 : e ∈ L.filter fun e => e.card = 2 ∧ v ∈ e :=
            mem_filter.mpr ⟨(mem_filter.mp (hEsub (hMtE heMt))).1, (mem_filter.mp (hEsub (hMtE heMt))).2, hve⟩
          have hpos : 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Mt).card :=
            card_pos.mpr ⟨e, mem_inter.mpr ⟨heL2, heMt⟩⟩
          have hprev_eq : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card = futA v + 1 := by
            have hset : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t') =
                insert t (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
              ext t'; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; dsimp only [t]; constructor
              · intro ⟨hle, hA⟩
                by_cases heq : t'.1 = s
                · exact Or.inl heq
                · exact Or.inr ⟨by omega, hA⟩
              · rintro (heq | ⟨hlt, hA⟩)
                · have ht'eq : t' = t := Fin.ext heq
                  exact ⟨by omega, ht'eq ▸ hvA⟩
                · exact ⟨by omega, hA⟩
            rw [hset, card_insert_of_notMem (by simp [t])]
          have hcov_v := hcovM v
          rw [hprev_eq] at hcov_v
          change need v - futA v ≤ mdegPrev v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Mt).card
          change need v - (futA v + 1) ≤ mdegPrev v at hcov_v
          omega
        · have hge : need v - futA v ≤ mdegPrev v := by
            by_contra hlt; exact hvDyn (mem_filter.mpr ⟨hvA, by omega⟩)
          change need v - futA v ≤ mdegPrev v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Mt).card
          omega
      · have hprev_eq : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t') =
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          ext t'; simp only [mem_filter, mem_univ, true_and]; dsimp only [t]; constructor
          · intro ⟨hle, hA⟩; refine ⟨?_, hA⟩
            by_contra hlt; have heq : t' = t := Fin.ext (by dsimp only [t]; omega); exact hvA (heq ▸ hA)
          · intro ⟨hlt, hA⟩; exact ⟨by omega, hA⟩
        have hcov_v := hcovM v
        rw [hprev_eq] at hcov_v
        change need v - futA v ≤ mdegPrev v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Mt).card
        change need v - futA v ≤ mdegPrev v at hcov_v
        omega

-- Section 3: L_2-forest F ⊆ P and direct hMcore closer!
lemma close_of_forest_precover (L : Finset (Finset (Fin 13)))
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (F : Finset (Fin 13))
    (hF_acyc : ∀ B ⊆ F, B.Nonempty →
      ∃ x ∈ B, ((L.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (N0 : Fin 7 → Finset (Finset (Fin 13)))
    (_hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disj : ∀ A e, e ∈ N0 (c3 A) → Disjoint A.1 e)
    (hN0_F : ∀ v ∈ F, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hN0_nF : ∀ v, v ∉ F → ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) :
    False := by
  obtain ⟨M, hMsub, _, _, hMno⟩ := hMcore
  refine hMno ⟨7, c3, N0, hc3, hN0_match, hN0_disj, ?_, ?_⟩
  · intro v
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0 ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0 :=
      sdiff_subset_sdiff (fun e he => mem_filter.mpr ⟨hMsub (mem_filter.mp he).1, (mem_filter.mp he).2⟩) subset_rfl
    have hc := card_le_card hsub
    by_cases hvF : v ∈ F
    · have := hN0_F v hvF; omega
    · have := hN0_nF v hvF; omega
  · intro B hBsub hBne
    have hBF : B ⊆ F := fun v hvB => by
      have hvT := (mem_filter.mp (hBsub hvB)).2
      by_contra hvF
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0 ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0 :=
        sdiff_subset_sdiff (fun e he => mem_filter.mpr ⟨hMsub (mem_filter.mp he).1, (mem_filter.mp he).2⟩) subset_rfl
      have hc := card_le_card hsub
      have := hN0_nF v hvF; omega
    obtain ⟨x, hxB, hx1⟩ := hF_acyc B hBF hBne
    refine ⟨x, hxB, (card_le_card ?_).trans hx1⟩
    intro e he
    obtain ⟨heM, hxe, heB⟩ := mem_filter.mp he
    obtain ⟨heM2, _⟩ := mem_sdiff.mp heM
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hMsub (mem_filter.mp heM2).1, (mem_filter.mp heM2).2⟩, hxe, heB⟩

-- Helper: star/block L_2-forest extraction on P = {v : 7 <= d_2 v}
lemma exists_L2_forest (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (P : Finset (Fin 13)) (hPne : P.Nonempty) :
    ∃ s ∈ P, ∃ F ⊆ P,
      s ∈ F ∧
      (∀ v ∈ P, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ (L.filter fun e => e.card = 2 ∧ s ∈ e).card) ∧
      (∀ B ⊆ F, B.Nonempty →
        ∃ x ∈ B, ((L.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) ∧
      (2 ≤ P.card → 2 ≤ F.card) ∧
      (∀ b ∈ L.filter fun b => 3 ≤ b.card, (b ∩ P).card ≤ F.card) ∧
      (∀ b ∈ L.filter fun b => 3 ≤ b.card, 2 ≤ (b ∩ P).card →
        F.card = P.card ∨ (b ∩ P).card + 1 ≤ F.card) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d2 : Fin 13 → ℕ := fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  obtain ⟨s, hsP, hsmax⟩ := Finset.exists_max_image P d2 hPne
  -- Helper: any star (I ∪ {u}) where I has no internal L_2-edges is L_2-acyclic!
  have hstar_acyc : ∀ (I : Finset (Fin 13)) (u : Fin 13),
      (∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ I)) →
      ∀ B ⊆ insert u I, B.Nonempty →
        ∃ x ∈ B, ((L.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    intro I u hI B hBsub hBne
    by_cases hBI : (B ∩ I).Nonempty
    · obtain ⟨x, hxBI⟩ := hBI
      obtain ⟨hxB, hxI⟩ := mem_inter.mp hxBI
      refine ⟨x, hxB, ?_⟩
      -- Every L2-edge containing x inside B must be {x, u} (at most 1 edge!)
      have hsub : ((L.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, u}} := fun e he => by
        obtain ⟨heL2, hxe, heB⟩ := mem_filter.mp he
        have he2 : e.card = 2 := (mem_filter.mp heL2).2
        have hue : u ∈ e := by
          by_contra hun
          refine hI e heL2 fun y hy => ?_
          rcases mem_insert.mp (hBsub (heB hy)) with rfl | hyI
          · exact absurd hy hun
          · exact hyI
        have hxu : x ≠ u := fun h => by
          subst h
          have her1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hxe, he2]
          obtain ⟨y, hy⟩ := card_eq_one.mp her1
          have hy_mem : y ∈ e.erase x := hy ▸ mem_singleton_self y
          have hxy : y ≠ x := (mem_erase.mp hy_mem).1
          have hyI : y ∈ I := by
            rcases mem_insert.mp (hBsub (heB (mem_erase.mp hy_mem).2)) with rfl | hyI
            · exact absurd rfl hxy
            · exact hyI
          refine hI e heL2 fun z hz => ?_
          by_cases hzx : z = x
          · exact hzx ▸ hxI
          · have hz_er : z ∈ e.erase x := mem_erase.mpr ⟨hzx, hz⟩
            rw [hy, mem_singleton] at hz_er; exact hz_er ▸ hyI
        have he_eq : e = {x, u} := (eq_of_subset_of_card_le
          (insert_subset hxe (singleton_subset_iff.mpr hue)) (by rw [card_pair hxu, he2])).symm
        exact mem_singleton.mpr he_eq
      exact (card_le_card hsub).trans (by simp)
    · -- B ∩ I = ∅ and B ⊆ insert u I => B = {u}, zero edges inside B!
      obtain ⟨x, hxB⟩ := hBne
      have hx_eq : x = u := by
        rcases mem_insert.mp (hBsub hxB) with rfl | hxI
        · rfl
        · exact absurd ⟨x, mem_inter.mpr ⟨hxB, hxI⟩⟩ hBI
      have hB_eq : B = {u} := eq_of_subset_of_card_le
        (fun y hy => by
          rcases mem_insert.mp (hBsub hy) with rfl | hyI
          · exact mem_singleton_self y
          · exact absurd ⟨y, mem_inter.mpr ⟨hy, hyI⟩⟩ hBI)
        (by rw [card_singleton]; exact card_pos.mpr ⟨x, hxB⟩)
      refine ⟨u, hx_eq ▸ hxB, ?_⟩
      have hempty : ((L.filter fun e => e.card = 2).filter fun e => u ∈ e ∧ e ⊆ B).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
        have hc := card_le_card (mem_filter.mp he).2.2
        rw [hB_eq, card_singleton] at hc; omega
      omega
  -- Check if any b ∈ L3 has (b ∩ P).card >= 2
  by_cases hex2 : (L3.filter fun b => 2 ≤ (b ∩ P).card).Nonempty
  · obtain ⟨bm, hbmF, hbmMax⟩ := exists_max_image (L3.filter fun b => 2 ≤ (b ∩ P).card) (fun b => (b ∩ P).card) hex2
    obtain ⟨hbmL3, hbm2⟩ := mem_filter.mp hbmF
    obtain ⟨hbmL, hbm3⟩ := mem_filter.mp hbmL3
    have hI_no : ∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ bm ∩ P) := fun e heL2 hsub => by
      have heL : e ∈ L := (mem_filter.mp heL2).1
      have he2 : e.card = 2 := (mem_filter.mp heL2).2
      have hne : e ≠ bm := fun h => by subst h; omega
      have h2le : 2 ≤ (e ∩ bm).card := by
        have : e ⊆ e ∩ bm := fun x hx => mem_inter.mpr ⟨hx, (mem_inter.mp (hsub hx)).1⟩
        exact he2 ▸ card_le_card this
      have := hlin e heL bm hbmL hne; omega
    by_cases hsbm : s ∈ bm
    · -- s is already in bm ∩ P! If (bm ∩ P) ≠ P, add any u ∈ P \ bm!
      by_cases hsubP : P ⊆ bm ∩ P
      · refine ⟨s, hsP, bm ∩ P, inter_subset_right, mem_inter.mpr ⟨hsbm, hsP⟩, hsmax, ?_, ?_, ?_, ?_⟩
        · have hEq : insert s (bm ∩ P) = bm ∩ P := insert_eq_of_mem (mem_inter.mpr ⟨hsbm, hsP⟩)
          exact fun B hB => hstar_acyc (bm ∩ P) s hI_no B (hEq.symm ▸ hB)
        · intro _; omega
        · intro b _; exact card_le_card (inter_subset_right.trans hsubP)
        · intro _ _ _; exact Or.inl (congrArg Finset.card (eq_of_subset_of_card_le inter_subset_right (card_le_card hsubP)))
      · obtain ⟨u, huP, hun⟩ := not_subset.mp hsubP
        let F := insert u (bm ∩ P)
        have hF_sub : F ⊆ P := insert_subset huP inter_subset_right
        have hF_card : F.card = (bm ∩ P).card + 1 := card_insert_of_notMem hun
        refine ⟨s, hsP, F, hF_sub, mem_insert_of_mem (mem_inter.mpr ⟨hsbm, hsP⟩), hsmax,
          hstar_acyc (bm ∩ P) u hI_no, fun _ => by omega, ?_, ?_⟩
        · intro b hbL3
          by_cases hb2 : 2 ≤ (b ∩ P).card
          · have := hbmMax b (mem_filter.mpr ⟨hbL3, hb2⟩); omega
          · omega
        · intro b hbL3 hb2
          have := hbmMax b (mem_filter.mpr ⟨hbL3, hb2⟩); exact Or.inr (by omega)
    · -- s ∉ bm! Take F = insert s (bm ∩ P)!
      let F := insert s (bm ∩ P)
      have hs_not : s ∉ bm ∩ P := fun h => hsbm (mem_inter.mp h).1
      have hF_sub : F ⊆ P := insert_subset hsP inter_subset_right
      have hF_card : F.card = (bm ∩ P).card + 1 := card_insert_of_notMem hs_not
      refine ⟨s, hsP, F, hF_sub, mem_insert_self s _, hsmax,
        hstar_acyc (bm ∩ P) s hI_no, fun _ => by omega, ?_, ?_⟩
      · intro b hbL3
        by_cases hb2 : 2 ≤ (b ∩ P).card
        · have := hbmMax b (mem_filter.mpr ⟨hbL3, hb2⟩); omega
        · omega
      · intro b hbL3 hb2
        have := hbmMax b (mem_filter.mpr ⟨hbL3, hb2⟩); exact Or.inr (by omega)
  · -- Every b ∈ L3 has (b ∩ P).card <= 1!
    rw [not_nonempty_iff_eq_empty] at hex2
    have hall1 : ∀ b ∈ L3, (b ∩ P).card ≤ 1 := fun b hb => by
      by_contra hgt
      have : b ∈ L3.filter fun b => 2 ≤ (b ∩ P).card := mem_filter.mpr ⟨hb, by omega⟩
      rw [hex2] at this; exact notMem_empty b this
    by_cases hP2 : 2 ≤ P.card
    · have hex_u : (P.erase s).Nonempty := card_pos.mp (by rw [card_erase_of_mem hsP]; omega)
      obtain ⟨u, hu⟩ := hex_u
      let F : Finset (Fin 13) := {s, u}
      have hsu : s ≠ u := (mem_erase.mp hu).1.symm
      have hF_card : F.card = 2 := card_pair hsu
      have hI_no : ∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ {u}) := fun e he hsub => by
        have hc := card_le_card hsub; rw [(mem_filter.mp he).2, card_singleton] at hc; omega
      refine ⟨s, hsP, F, insert_subset hsP (singleton_subset_iff.mpr (mem_of_mem_erase hu)),
        mem_insert_self s {u}, hsmax, hstar_acyc {u} s hI_no, fun _ => by omega,
        fun b hb => by have := hall1 b hb; omega,
        fun b hb hb2 => by have := hall1 b hb; omega⟩
    · refine ⟨s, hsP, {s}, singleton_subset_iff.mpr hsP, mem_singleton_self s, hsmax, ?_,
        fun h => by omega, fun b hb => by have := hall1 b hb; rw [card_singleton]; omega, fun b hb hb2 => by have := hall1 b hb; omega⟩
      have hI_no : ∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ ∅) := fun e he hsub => by
        have hc := card_le_card hsub; rw [(mem_filter.mp he).2, card_empty] at hc; omega
      exact fun B hB => hstar_acyc ∅ s hI_no B (by simpa using hB)


-- Section 4: Multi-block bonus, w^2-minimal 7-coloring, and color-intersection bounds

lemma avail_ge_with_multibonus (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (B : Finset (Fin 13)) (hvB : v ∉ B) :
    let H := (L.filter fun b => 3 ≤ b.card ∧ v ∈ b ∧ (b ∩ B).Nonempty).card
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card + H ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card + B.card := by
  intro H
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  let Hit := Ev.filter fun e => ¬ Disjoint e B
  let Disj := Ev.filter fun e => Disjoint e B
  have hsplit : Ev.card = Disj.card + Hit.card := by
    have hu : Ev = Disj ∪ Hit := by
      ext e; simp only [Disj, Hit, mem_union, mem_filter]
      by_cases hd : Disjoint e B <;> simp [hd]
    have hd : Disjoint Disj Hit := disjoint_left.mpr fun e h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [hu, card_union_of_disjoint hd]
  let BHit := L.filter fun b => 3 ≤ b.card ∧ v ∈ b ∧ (b ∩ B).Nonempty
  -- Map each e ∈ Hit to its unique vertex in e ∩ B, and each b ∈ BHit to a chosen vertex in b ∩ B!
  have he_ex : ∀ e ∈ Hit, ∃ u ∈ B, u ∈ e ∧ u ≠ v := fun e he => by
    obtain ⟨heEv, hnd⟩ := mem_filter.mp he
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨u, hue, huB⟩ := hnd
    exact ⟨u, huB, hue, fun h => hvB (h ▸ huB)⟩
  let N2B : Finset (Fin 13) := Hit.image fun e => if h : e ∈ Hit then (he_ex e h).choose else v
  let ZB : Finset (Fin 13) := BHit.image fun b => if h : b ∈ BHit then (mem_filter.mp h).2.2.2.choose else v
  have hN2B_card : N2B.card = Hit.card := by
    refine card_image_of_injOn fun e₁ h1 e₂ h2 heq => ?_
    have h1' : e₁ ∈ Hit := mem_coe.mp h1
    have h2' : e₂ ∈ Hit := mem_coe.mp h2
    rw [dif_pos h1', dif_pos h2'] at heq
    set u := (he_ex e₁ h1').choose
    have hu1 : u ∈ e₁ := (he_ex e₁ h1').choose_spec.2.1
    have huv : u ≠ v := (he_ex e₁ h1').choose_spec.2.2
    have hu2 : u ∈ e₂ := heq ▸ (he_ex e₂ h2').choose_spec.2.1
    have he1 := mem_filter.mp (mem_filter.mp h1').1
    have he2 := mem_filter.mp (mem_filter.mp h2').1
    have h1eq : e₁ = {u, v} := (eq_of_subset_of_card_le
      (insert_subset hu1 (singleton_subset_iff.mpr he1.2.2)) (by rw [card_pair huv, he1.2.1])).symm
    have h2eq : e₂ = {u, v} := (eq_of_subset_of_card_le
      (insert_subset hu2 (singleton_subset_iff.mpr he2.2.2)) (by rw [card_pair huv, he2.2.1])).symm
    exact h1eq.trans h2eq.symm
  have hZB_card : ZB.card = BHit.card := by
    refine card_image_of_injOn fun b₁ h1 b₂ h2 heq => ?_
    have h1' : b₁ ∈ BHit := mem_coe.mp h1
    have h2' : b₂ ∈ BHit := mem_coe.mp h2
    rw [dif_pos h1', dif_pos h2'] at heq
    set z := (mem_filter.mp h1').2.2.2.choose
    have hz1 : z ∈ b₁ ∩ B := (mem_filter.mp h1').2.2.2.choose_spec
    have hz2 : z ∈ b₂ ∩ B := heq ▸ (mem_filter.mp h2').2.2.2.choose_spec
    have hzv : z ≠ v := fun h => hvB (h ▸ (mem_inter.mp hz1).2)
    by_contra hne
    have h2le : 2 ≤ (b₁ ∩ b₂).card := by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hz1).1, (mem_inter.mp hz2).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1').2.2.1, (mem_filter.mp h2').2.2.1⟩)))
      rw [card_pair hzv] at this; exact this
    have := hlin b₁ (mem_filter.mp h1').1 b₂ (mem_filter.mp h2').1 hne; omega
  have hN2B_sub : N2B ⊆ B := fun x hx => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx; rw [dif_pos he]; exact (he_ex e he).choose_spec.1
  have hZB_sub : ZB ⊆ B := fun x hx => by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx; rw [dif_pos hb]; exact (mem_inter.mp (mem_filter.mp hb).2.2.2.choose_spec).2
  have hdisj_NZ : Disjoint N2B ZB := disjoint_left.mpr fun x hx1 hx2 => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx1
    obtain ⟨b, hb, heq⟩ := mem_image.mp hx2
    rw [dif_pos he, dif_pos hb] at heq
    set u := (he_ex e he).choose
    have hue : u ∈ e := (he_ex e he).choose_spec.2.1
    have huv : u ≠ v := (he_ex e he).choose_spec.2.2
    have hub : u ∈ b := (mem_inter.mp (heq ▸ (mem_filter.mp hb).2.2.2.choose_spec)).1
    have heL := (mem_filter.mp (mem_filter.mp he).1).1
    have he2 := (mem_filter.mp (mem_filter.mp he).1).2.1
    have hve := (mem_filter.mp (mem_filter.mp he).1).2.2
    have hbL := (mem_filter.mp hb).1
    have hb3 := (mem_filter.mp hb).2.1
    have hvb := (mem_filter.mp hb).2.2.1
    have hne : e ≠ b := fun h => by subst h; omega
    have h2le : 2 ≤ (e ∩ b).card := by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨hue, hub⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hve, hvb⟩)))
      rw [card_pair huv] at this; exact this
    have := hlin e heL b hbL hne; omega
  have hleB : N2B.card + ZB.card ≤ B.card := by
    rw [← card_union_of_disjoint hdisj_NZ]; exact card_le_card (union_subset hN2B_sub hZB_sub)
  dsimp only [H, BHit, Ev, Disj] at hsplit hN2B_card hZB_card hleB ⊢
  omega

-- Helper: intersection of two color classes S c₁ and S c₂ has size <= cnt c₁ * cnt c₂
lemma inter_S_le_mul_cnt (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (c₁ c₂ : Fin k) (hne : c₁ ≠ c₂) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let F1 := L3.attach.filter fun A => c3 A = c₁
    let F2 := L3.attach.filter fun A => c3 A = c₂
    ((F1.biUnion fun A => A.1) ∩ (F2.biUnion fun B => B.1)).card ≤ F1.card * F2.card := by
  intro L3 F1 F2
  have hsub : (F1.biUnion fun A => A.1) ∩ (F2.biUnion fun B => B.1) ⊆
      (F1 ×ˢ F2).biUnion fun p => p.1.1 ∩ p.2.1 := fun x hx => by
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx1
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx2
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨hA, hB⟩, mem_inter.mpr ⟨hxA, hxB⟩⟩
  calc ((F1.biUnion fun A => A.1) ∩ (F2.biUnion fun B => B.1)).card
      ≤ ((F1 ×ˢ F2).biUnion fun p => p.1.1 ∩ p.2.1).card := card_le_card hsub
    _ ≤ ∑ p ∈ F1 ×ˢ F2, (p.1.1 ∩ p.2.1).card := card_biUnion_le
    _ ≤ ∑ _p ∈ F1 ×ˢ F2, 1 := sum_le_sum fun p hp => by
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        have hneAB : p.1.1 ≠ p.2.1 := fun heq => by
          have : p.1 = p.2 := Subtype.ext heq
          exact hne ((mem_filter.mp h1).2.symm.trans (this ▸ (mem_filter.mp h2).2))
        exact hlin p.1.1 (mem_filter.mp p.1.2).1 p.2.1 (mem_filter.mp p.2.2).1 hneAB
    _ = F1.card * F2.card := by simp [card_product]

-- w^2-minimal proper 7-coloring of L_3 (for n4 = 5, 2 <= n3 <= 6, ¬∃ 6-col, ∃ 7-col)
set_option maxHeartbeats 800000 in
lemma exists_w2min_col7 (L : Finset (Finset (Fin 13)))
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL3_lo : 7 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 11)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hno6 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hex7 : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let n3 := (L.filter fun b => b.card = 3).card
    ∃ c3 : ↑L3 → Fin 7,
      let S := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
      let a := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
      let b := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
      let w := fun c : Fin 7 => (S c).card
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, w c = 4 * a c + 3 * b c) ∧
      (∀ c, (L3.attach.filter fun A => c3 A = c).card = a c + b c) ∧
      (∀ c, a c ≤ 2) ∧
      (∑ c : Fin 7, a c = 5) ∧
      (∑ c : Fin 7, b c = n3) ∧
      (2 ≤ n3 ∧ n3 ≤ 6) ∧
      (∀ c, 3 ≤ w c) ∧
      (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → (S c₁ ∩ S c₂).Nonempty) ∧
      (∀ (c₁ c₂ : Fin 7) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty) ∧
      (∀ c, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1) := by
  intro L3 n3
  have hn3_eq : L3.card = 5 + n3 := by
    let L4 := L.filter fun b => b.card = 4
    let L3_3 := L.filter fun b => b.card = 3
    have hu : L3 = L4 ∪ L3_3 := by
      ext x; simp only [L3, L4, L3_3, mem_filter, mem_union]
      constructor
      · rintro ⟨hxL, hx3⟩; have := hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
      · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
    have hd : Disjoint L4 L3_3 := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hu, card_union_of_disjoint hd]; change L4.card + n3 = 5 + n3; change L4.card = 5 at hn4; omega
  have hn3_rng : 2 ≤ n3 ∧ n3 ≤ 6 := by
    change 7 ≤ L3.card at hL3_lo; change L3.card ≤ 11 at hL3_hi; omega
  let Sfn : (↑L3 → Fin 7) → Fin 7 → Finset (Fin 13) := fun col c =>
    (L3.attach.filter fun A => col A = c).biUnion fun A => A.1
  let Valid : Finset (↑L3 → Fin 7) :=
    univ.filter fun col => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B
  have hVne : Valid.Nonempty := by
    obtain ⟨c0, hc0⟩ := hex7; exact ⟨c0, mem_filter.mpr ⟨mem_univ c0, hc0⟩⟩
  rcases Finset.exists_min_image Valid (fun col => ∑ c : Fin 7, (Sfn col c).card ^ 2) hVne with ⟨c3, hc3V, hc3min⟩
  have hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := (mem_filter.mp hc3V).2
  let S : Fin 7 → Finset (Fin 13) := Sfn c3
  let a : Fin 7 → ℕ := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b : Fin 7 → ℕ := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  let w : Fin 7 → ℕ := fun c => (S c).card
  have hpw_disj : ∀ (col : ↑L3 → Fin 7), (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
      ∀ c : Fin 7, (Sfn col c).card = ∑ A ∈ L3.attach.filter (fun A => col A = c), A.1.card := fun col hcol c => by
    refine card_biUnion fun A hA B hB hne => ?_
    by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨u, huA, huB⟩ := hnd
    exact hcol A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hcnt_eq : ∀ c : Fin 7, (L3.attach.filter fun A => c3 A = c).card = a c + b c := fun c => by
    let Fc := L3.attach.filter fun A => c3 A = c
    let F4 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3
    have hu : Fc = F4 ∪ F3 := by
      ext A; simp only [Fc, F4, F3, mem_filter, mem_union, mem_attach, true_and]
      have hA3 : 3 ≤ A.1.card := (mem_filter.mp A.2).2
      have hA4 : A.1.card ≤ 4 := hb4 A.1 (mem_filter.mp A.2).1
      constructor
      · intro hc; by_cases h4 : A.1.card = 4; exact Or.inl ⟨hc, h4⟩; exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    change Fc.card = F4.card + F3.card
    rw [hu, card_union_of_disjoint hd]
  have hw_eq : ∀ c : Fin 7, w c = 4 * a c + 3 * b c := fun c => by
    change (Sfn c3 c).card = 4 * a c + 3 * b c
    rw [hpw_disj c3 hc3 c]
    let Fc := L3.attach.filter fun A => c3 A = c
    let F4 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3
    have hu : Fc = F4 ∪ F3 := by
      ext A; simp only [Fc, F4, F3, mem_filter, mem_union, mem_attach, true_and]
      have hA3 : 3 ≤ A.1.card := (mem_filter.mp A.2).2
      have hA4 : A.1.card ≤ 4 := hb4 A.1 (mem_filter.mp A.2).1
      constructor
      · intro hc; by_cases h4 : A.1.card = 4; exact Or.inl ⟨hc, h4⟩; exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    change ∑ A ∈ Fc, A.1.card = 4 * F4.card + 3 * F3.card
    rw [hu, sum_union hd]
    have h4 : ∑ A ∈ F4, A.1.card = 4 * F4.card := by
      calc ∑ A ∈ F4, A.1.card = ∑ _A ∈ F4, 4 := sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 4 * F4.card := by simp [mul_comm]
    have h3 : ∑ A ∈ F3, A.1.card = 3 * F3.card := by
      calc ∑ A ∈ F3, A.1.card = ∑ _A ∈ F3, 3 := sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 3 * F3.card := by simp [mul_comm]
    omega
  have ha_le2 : ∀ c : Fin 7, a c ≤ 2 := fun c => by
    by_contra hgt
    have hge3 : 3 ≤ (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card := by
      change ¬ (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card ≤ 2 at hgt; omega
    obtain ⟨s3, hs3sub, hs3card⟩ := exists_subset_card_eq hge3
    obtain ⟨A₁, A₂, A₃, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3card
    have hm1 := hs3sub (hs3eq ▸ mem_insert_self _ _)
    have hm2 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hm3 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hdisj : ∀ X Y : ↑L3, X ≠ Y → c3 X = c → c3 Y = c → Disjoint X.1 Y.1 := fun X Y hne hX hY => by
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨u, huX, huY⟩ := hnd
      exact hc3 X Y hne ⟨u, mem_inter.mpr ⟨huX, huY⟩⟩ (hX.trans hY.symm)
    exact hno3 ⟨A₁.1, (mem_filter.mp A₁.2).1, A₂.1, (mem_filter.mp A₂.2).1, A₃.1, (mem_filter.mp A₃.2).1,
      (mem_filter.mp hm1).2.2, (mem_filter.mp hm2).2.2, (mem_filter.mp hm3).2.2,
      hdisj A₁ A₂ h12 (mem_filter.mp hm1).2.1 (mem_filter.mp hm2).2.1,
      hdisj A₁ A₃ h13 (mem_filter.mp hm1).2.1 (mem_filter.mp hm3).2.1,
      hdisj A₂ A₃ h23 (mem_filter.mp hm2).2.1 (mem_filter.mp hm3).2.1⟩
  have hsum_a : ∑ c : Fin 7, a c = 5 := by
    have h1 : ∑ c : Fin 7, a c = (L3.attach.filter fun A => A.1.card = 4).card := by
      rw [← card_biUnion (by intro c₁ _ c₂ _ hne; exact disjoint_left.mpr fun A h1 h2 => hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))]
      congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
      exact ⟨fun ⟨_, _, h4⟩ => h4, fun h4 => ⟨c3 A, rfl, h4⟩⟩
    rw [h1]
    have h2 : (L3.attach.filter fun A => A.1.card = 4).card = (L.filter fun x => x.card = 4).card :=
      card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx).2⟩, rfl⟩)
    rw [h2, hn4]
  have hsum_b : ∑ c : Fin 7, b c = n3 := by
    have h1 : ∑ c : Fin 7, b c = (L3.attach.filter fun A => A.1.card = 3).card := by
      rw [← card_biUnion (by intro c₁ _ c₂ _ hne; exact disjoint_left.mpr fun A h1 h2 => hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))]
      congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
      exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨c3 A, rfl, h3⟩⟩
    rw [h1]
    exact card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx).2⟩, rfl⟩)
  -- Every pair of distinct colors intersects (otherwise merge into a proper 6-coloring, contradicting hno6!)
  have hinter_all : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → (S c₁ ∩ S c₂).Nonempty := fun c₁ c₂ hne => by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hdisj12 : Disjoint (S c₁) (S c₂) := disjoint_iff_inter_eq_empty.mpr hemp
    -- Map Fin 7 -> Fin 6 collapsing c₁ and c₂!
    -- Specifically, merge max(c₁, c₂) into min(c₁, c₂) and shift colors > max(c₁, c₂) down by 1!
    let cmax : Fin 7 := if c₁.1 < c₂.1 then c₂ else c₁
    let cmin : Fin 7 := if c₁.1 < c₂.1 then c₁ else c₂
    have hlt : cmin.1 < cmax.1 := by
      dsimp only [cmin, cmax]; split_ifs with h
      · exact h
      · have : c₁.1 ≠ c₂.1 := fun heq => hne (Fin.ext heq); omega
    let f : Fin 7 → Fin 6 := fun c =>
      if h1 : c = cmax then ⟨cmin.1, by omega⟩
      else if h2 : c.1 < cmax.1 then ⟨c.1, by omega⟩
      else ⟨c.1 - 1, by have := c.2; omega⟩
    have hf_eq : ∀ x y : Fin 7, f x = f y → x = y ∨ (x = c₁ ∧ y = c₂) ∨ (x = c₂ ∧ y = c₁) := fun x y hxy => by
      by_cases hx : x = cmax <;> by_cases hy : y = cmax
      · exact Or.inl (hx.trans hy.symm)
      · have hv := congrArg Fin.val hxy
        dsimp only [f] at hv; rw [dif_pos hx, dif_neg hy] at hv
        split_ifs at hv with hy_lt
        · dsimp only at hv
          have hy_eq : y = cmin := Fin.ext (by omega)
          dsimp only [cmin, cmax] at hx hy_eq; split_ifs at hx hy_eq
          · exact Or.inr (Or.inr ⟨hx, hy_eq⟩)
          · exact Or.inr (Or.inl ⟨hx, hy_eq⟩)
        · dsimp only at hv
          have : y.1 ≠ cmax.1 := fun h => hy (Fin.ext h); omega
      · have hv := congrArg Fin.val hxy
        dsimp only [f] at hv; rw [dif_neg hx, dif_pos hy] at hv
        split_ifs at hv with hx_lt
        · dsimp only at hv
          have hx_eq : x = cmin := Fin.ext (by omega)
          dsimp only [cmin, cmax] at hx_eq hy; split_ifs at hx_eq hy
          · exact Or.inr (Or.inl ⟨hx_eq, hy⟩)
          · exact Or.inr (Or.inr ⟨hx_eq, hy⟩)
        · dsimp only at hv
          have : x.1 ≠ cmax.1 := fun h => hx (Fin.ext h); omega
      · have hv := congrArg Fin.val hxy
        dsimp only [f] at hv; rw [dif_neg hx, dif_neg hy] at hv
        have hxne : x.1 ≠ cmax.1 := fun h => hx (Fin.ext h)
        have hyne : y.1 ≠ cmax.1 := fun h => hy (Fin.ext h)
        split_ifs at hv <;> (dsimp only at hv; exact Or.inl (Fin.ext (by omega)))
    refine hno6 ⟨fun A => f (c3 A), fun A B hAB hABi heq => ?_⟩
    rcases hf_eq (c3 A) (c3 B) heq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hc3 A B hAB hABi h
    · obtain ⟨u, hu⟩ := hABi
      have hu1 : u ∈ S c₁ := mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, h1⟩, (mem_inter.mp hu).1⟩
      have hu2 : u ∈ S c₂ := mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, h2⟩, (mem_inter.mp hu).2⟩
      exact disjoint_left.mp hdisj12 hu1 hu2
    · obtain ⟨u, hu⟩ := hABi
      have hu2 : u ∈ S c₂ := mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, h1⟩, (mem_inter.mp hu).1⟩
      have hu1 : u ∈ S c₁ := mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, h2⟩, (mem_inter.mp hu).2⟩
      exact disjoint_left.mp hdisj12 hu1 hu2
  have hw_ge3 : ∀ c : Fin 7, 3 ≤ w c := fun c => by
    have hne0 : ∃ c' : Fin 7, c ≠ c' := by
      by_cases h0 : c = 0; exact ⟨1, by rw [h0]; decide⟩; exact ⟨0, h0⟩
    obtain ⟨c', hcc'⟩ := hne0
    obtain ⟨u, hu⟩ := hinter_all c c' hcc'
    have huS : u ∈ S c := (mem_inter.mp hu).1
    obtain ⟨A, hAf, _⟩ := mem_biUnion.mp huS
    have hcnt_pos : 1 ≤ a c + b c := by
      rw [← hcnt_eq c]; exact card_pos.mpr ⟨A, hAf⟩
    have := hw_eq c; omega
  have hw2_inter : ∀ (c₁ c₂ : Fin 7) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty := by
    intro c₁ c₂ A hcA hlt
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hdisjA : Disjoint A.1 (S c₂) := disjoint_iff_inter_eq_empty.mpr hemp
    have hne12 : c₁ ≠ c₂ := fun h => by subst h; omega
    let c3' : ↑L3 → Fin 7 := fun X => if X = A then c₂ else c3 X
    have hc3' : ∀ X Y : ↑L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c3' X ≠ c3' Y := fun X Y hXY hXYi => by
      dsimp only [c3']; split_ifs with hX hY hY
      · exact absurd (hX.trans hY.symm) hXY
      · intro hYc2; obtain ⟨u, hu⟩ := hXYi
        exact disjoint_left.mp hdisjA (hX ▸ (mem_inter.mp hu).1)
          (mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨mem_attach _ _, hYc2.symm⟩, (mem_inter.mp hu).2⟩)
      · intro hXc2; obtain ⟨u, hu⟩ := hXYi
        exact disjoint_left.mp hdisjA (hY ▸ (mem_inter.mp hu).2)
          (mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_attach _ _, hXc2⟩, (mem_inter.mp hu).1⟩)
      · exact hc3 X Y hXY hXYi
    have hc3'V : c3' ∈ Valid := mem_filter.mpr ⟨mem_univ c3', hc3'⟩
    have hmin := hc3min c3' hc3'V
    have hS'1 : (Sfn c3' c₁).card + A.1.card = w c₁ := by
      rw [hpw_disj c3' hc3' c₁]; change _ = (Sfn c3 c₁).card; rw [hpw_disj c3 hc3 c₁]
      have hset : L3.attach.filter (fun X => c3 X = c₁) = insert A (L3.attach.filter fun X => c3' X = c₁) := by
        ext X; simp only [mem_filter, mem_attach, true_and, mem_insert, c3']
        by_cases hX : X = A
        · subst hX; simp [hcA, hne12.symm]
        · simp [hX]
      rw [hset, sum_insert (by simp [c3', hne12.symm]), add_comm]
    have hS'2 : (Sfn c3' c₂).card = w c₂ + A.1.card := by
      rw [hpw_disj c3' hc3' c₂]; change _ = (Sfn c3 c₂).card + A.1.card; rw [hpw_disj c3 hc3 c₂]
      have hset : L3.attach.filter (fun X => c3' X = c₂) = insert A (L3.attach.filter fun X => c3 X = c₂) := by
        ext X; simp only [mem_filter, mem_attach, true_and, mem_insert, c3']
        by_cases hX : X = A
        · subst hX; simp [hcA, hne12]
        · simp [hX]
      rw [hset, sum_insert (by simp [hcA, hne12]), add_comm]
    have hS'oth : ∀ c : Fin 7, c ≠ c₁ → c ≠ c₂ → (Sfn c3' c).card = w c := fun c h1 h2 => by
      have hfilt : L3.attach.filter (fun X => c3' X = c) = L3.attach.filter (fun X => c3 X = c) := by
        ext X; simp only [mem_filter, mem_attach, true_and, c3']
        by_cases hX : X = A
        · subst hX; simp [hcA, h1.symm, h2.symm]
        · simp [hX]
      change ((L3.attach.filter fun X => c3' X = c).biUnion fun X => X.1).card =
        ((L3.attach.filter fun X => c3 X = c).biUnion fun X => X.1).card
      rw [hfilt]
    have hsum_eq := sum_update_two (fun c => (Sfn c3 c).card ^ 2) (fun c => (Sfn c3' c).card ^ 2)
      c₁ c₂ hne12 (fun c h1 h2 => by rw [hS'oth c h1 h2])
    have hlt_sq : (Sfn c3' c₁).card ^ 2 + (Sfn c3' c₂).card ^ 2 < (Sfn c3 c₁).card ^ 2 + (Sfn c3 c₂).card ^ 2 := by
      have ha_pos : 1 ≤ A.1.card := by have := (mem_filter.mp A.2).2; omega
      have hw1 : (Sfn c3 c₁).card = (Sfn c3' c₁).card + A.1.card := hS'1.symm
      have hw2 : (Sfn c3' c₂).card = (Sfn c3 c₂).card + A.1.card := hS'2
      nlinarith
    omega
  have hlight_one : ∀ c : Fin 7, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1 := fun c hw => by
    rw [hcnt_eq c]; have h1 := hw_eq c; have h2 := hw_ge3 c; omega
  exact ⟨c3, hc3, hw_eq, hcnt_eq, ha_le2, hsum_a, hsum_b, hn3_rng, hw_ge3, hinter_all, hw2_inter, hlight_one⟩

-- Section 5: P counting bounds (|W0| = 0 -> |W1| <= 8, |P| = 8 -> sum d3 >= 2*n3 - 1) and Lex schedule

lemma w1_le_8_of_w0_eq_0 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hW0 : (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0) :
    (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 8 := by
  let L4 := L.filter fun b => b.card = 4
  let d4 : Fin 13 → ℕ := fun v => (L4.filter fun b => v ∈ b).card
  have hd4_pos : ∀ v : Fin 13, 1 ≤ d4 v := fun v => by
    by_contra h0
    have hmem : v ∈ univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 := by
      refine mem_filter.mpr ⟨mem_univ v, ?_⟩
      have : (L.filter fun b => b.card = 4 ∧ v ∈ b) = L4.filter fun b => v ∈ b := by ext b; simp [L4, and_assoc]
      rw [this]; change d4 v = 0; omega
    have hpos : 0 < (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card :=
      card_pos.mpr ⟨v, hmem⟩
    omega
  have hsum_d4 : ∑ v : Fin 13, d4 v = 20 := by
    have h1 := sum_d4_eq L
    have h2 : ∑ v : Fin 13, d4 v = ∑ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card :=
      sum_congr rfl fun v _ => by dsimp only [d4]; congr 1; ext b; simp [L4, and_assoc]
    rw [h2, h1, hn4]
  let W1 := univ.filter fun v : Fin 13 => d4 v = 1
  let W2 := univ.filter fun v : Fin 13 => 2 ≤ d4 v
  have hpart : W1.card + W2.card = 13 := by
    have hu : (univ : Finset (Fin 13)) = W1 ∪ W2 := by
      ext v; simp only [W1, W2, mem_union, mem_filter, mem_univ, true_and]
      have := hd4_pos v; by_cases h1 : d4 v = 1 <;> simp [h1]; omega
    have hd : Disjoint W1 W2 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hd, ← hu, card_univ, Fintype.card_fin]
  have hW1_eq : W1 = univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 := by
    ext v; simp only [W1, d4, L4, mem_filter, mem_univ, true_and]
    have hEq : (L.filter fun b => b.card = 4).filter (fun b => v ∈ b) = L.filter fun b => b.card = 4 ∧ v ∈ b := by
      ext b; simp [and_assoc]
    rw [hEq]
  rw [← hW1_eq]
  by_contra hgt
  have hsum_W2 : ∑ v ∈ W2, d4 v + W1.card = 20 := by
    have hu : (univ : Finset (Fin 13)) = W1 ∪ W2 := by
      ext v; simp only [W1, W2, mem_union, mem_filter, mem_univ, true_and]
      have := hd4_pos v; by_cases h1 : d4 v = 1 <;> simp [h1]; omega
    have hd : Disjoint W1 W2 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h1 : ∑ v : Fin 13, d4 v = ∑ v ∈ W1, d4 v + ∑ v ∈ W2, d4 v := by rw [hu, sum_union hd]
    have hW1s : ∑ v ∈ W1, d4 v = W1.card := by
      calc ∑ v ∈ W1, d4 v = ∑ _v ∈ W1, 1 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = W1.card := by simp
    omega
  have hd4_le4 : ∀ v : Fin 13, d4 v ≤ 4 := fun v => by
    let Bv := L4.filter fun b => v ∈ b
    have hpw : (Bv : Set (Finset (Fin 13))).PairwiseDisjoint fun b => b.erase v := fun b₁ h1 b₂ h2 hne =>
      disjoint_left.mpr fun u hu1 hu2 => by
        have huv : u ≠ v := (mem_erase.mp hu1).1
        have h2le : 2 ≤ (b₁ ∩ b₂).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)))
          rw [card_pair huv] at this; exact this
        have := hlin b₁ (mem_filter.mp (mem_filter.mp h1).1).1 b₂ (mem_filter.mp (mem_filter.mp h2).1).1 hne; omega
    have hsub : insert v (Bv.biUnion fun b => b.erase v) ⊆ univ := subset_univ _
    have hnot : v ∉ Bv.biUnion fun b => b.erase v := fun h => by
      obtain ⟨b, _, hvb⟩ := mem_biUnion.mp h; exact (mem_erase.mp hvb).1 rfl
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hnot, card_biUnion hpw, card_univ, Fintype.card_fin] at hc
    have hsum3 : ∑ b ∈ Bv, (b.erase v).card = 3 * Bv.card := by
      calc ∑ b ∈ Bv, (b.erase v).card = ∑ _b ∈ Bv, 3 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2, (mem_filter.mp (mem_filter.mp hb).1).2]
        _ = 3 * Bv.card := by simp [mul_comm]
    change Bv.card ≤ 4; omega
  -- Also sum_{v ∈ W2} choose (d4 v) 2 <= choose 5 2 = 10 (each pair of 4-blocks shares <= 1 vertex)!
  have hpair_W2 : ∑ v ∈ W2, Nat.choose (d4 v) 2 ≤ 10 := by
    have hpw : (W2 : Set (Fin 13)).PairwiseDisjoint fun v => (L4.filter fun b => v ∈ b).powersetCard 2 :=
      fun v₁ _ v₂ _ hne => disjoint_left.mpr fun p hp1 hp2 => by
        obtain ⟨hp1sub, hp1c⟩ := mem_powersetCard.mp hp1
        obtain ⟨hp2sub, _⟩ := mem_powersetCard.mp hp2
        obtain ⟨b₁, b₂, hb12, rfl⟩ := card_eq_two.mp hp1c
        have hb1_1 := mem_filter.mp (hp1sub (mem_insert_self b₁ {b₂}))
        have hb2_1 := mem_filter.mp (hp1sub (mem_insert_of_mem (mem_singleton_self b₂)))
        have hb1_2 := mem_filter.mp (hp2sub (mem_insert_self b₁ {b₂}))
        have hb2_2 := mem_filter.mp (hp2sub (mem_insert_of_mem (mem_singleton_self b₂)))
        have h2le : 2 ≤ (b₁ ∩ b₂).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hb1_1.2, hb2_1.2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1_2.2, hb2_2.2⟩)))
          rw [card_pair hne] at this; exact this
        have := hlin b₁ (mem_filter.mp hb1_1.1).1 b₂ (mem_filter.mp hb2_1.1).1 hb12; omega
    have hsub : W2.biUnion (fun v => (L4.filter fun b => v ∈ b).powersetCard 2) ⊆ L4.powersetCard 2 :=
      biUnion_subset.mpr fun v _ p hp =>
        mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans (filter_subset _ _), (mem_powersetCard.mp hp).2⟩
    have hc := card_le_card hsub
    rw [card_biUnion hpw, card_powersetCard, show L4.card = 5 from hn4] at hc
    have hch52 : Nat.choose 5 2 = 10 := by decide
    have heq : ∑ v ∈ W2, ((L4.filter fun b => v ∈ b).powersetCard 2).card = ∑ v ∈ W2, Nat.choose (d4 v) 2 :=
      sum_congr rfl fun v _ => card_powersetCard 2 _
    omega
  -- Check: for any d ∈ {2, 3, 4}, choose d 2 >= 2*d - 3!
  -- Wait: d=2 -> 1 >= 1; d=3 -> 3 >= 3; d=4 -> 6 >= 5!
  -- Actually even sharper: for d ∈ {2,3,4}, choose d 2 + 3 >= 2*d (with equality at d=2,3 and +1 at d=4)!
  -- Sum over W2: 2 * sum_{v ∈ W2} d4 v <= 3 * W2.card + sum choose(d4 v, 2) <= 3 * W2.card + 10!
  -- Substitute sum d4 = 20 - W1.card and W2.card = 13 - W1.card:
  -- 2 * (20 - W1.card) <= 3 * (13 - W1.card) + 10 => W1.card <= 9!
  -- So W1.card = 9, W2.card = 4, sum_{v ∈ W2} d4 v = 11, and equality forces NO d4=4, so W2 has THREE d4=3 vertices!
  have hW1_le9 : W1.card ≤ 9 := by
    have h1 : ∀ v ∈ W2, 2 * d4 v ≤ 3 + Nat.choose (d4 v) 2 := fun v hv => by
      have hlo := (mem_filter.mp hv).2; have hhi := hd4_le4 v
      interval_cases h : d4 v <;> decide
    have h2 : 2 * ∑ v ∈ W2, d4 v ≤ 3 * W2.card + ∑ v ∈ W2, Nat.choose (d4 v) 2 := by
      calc 2 * ∑ v ∈ W2, d4 v = ∑ v ∈ W2, 2 * d4 v := mul_sum W2 _ 2
        _ ≤ ∑ v ∈ W2, (3 + Nat.choose (d4 v) 2) := sum_le_sum h1
        _ = 3 * W2.card + ∑ v ∈ W2, Nat.choose (d4 v) 2 := by rw [sum_add_distrib]; simp [mul_comm]
    omega
  have hW1_eq9 : W1.card = 9 := by omega
  have hW2_eq4 : W2.card = 4 := by omega
  have hsum_eq11 : ∑ v ∈ W2, d4 v = 11 := by omega
  -- Then at least 3 vertices in W2 have d4 v = 3 (if a vertex has d4=4, choose 4 2 = 6 > 2*4-3=5, giving sum choose >= 11 > 10!)
  let W3 := W2.filter fun v => d4 v = 3
  have hW3_ge3 : 3 ≤ W3.card := by
    have hno4 : ∀ v ∈ W2, d4 v ≤ 3 := fun v hv => by
      by_contra hgt4
      have hv4 : d4 v = 4 := by have := hd4_le4 v; omega
      have h1 : ∀ u ∈ W2.erase v, 2 * d4 u ≤ 3 + Nat.choose (d4 u) 2 := fun u hu => by
        have hlo := (mem_filter.mp (mem_of_mem_erase hu)).2; have hhi := hd4_le4 u
        interval_cases h : d4 u <;> decide
      have h2 : 2 * ∑ u ∈ W2.erase v, d4 u ≤ 3 * (W2.erase v).card + ∑ u ∈ W2.erase v, Nat.choose (d4 u) 2 := by
        calc 2 * ∑ u ∈ W2.erase v, d4 u = ∑ u ∈ W2.erase v, 2 * d4 u := mul_sum _ _ 2
          _ ≤ ∑ u ∈ W2.erase v, (3 + Nat.choose (d4 u) 2) := sum_le_sum h1
          _ = 3 * (W2.erase v).card + ∑ u ∈ W2.erase v, Nat.choose (d4 u) 2 := by rw [sum_add_distrib]; simp [mul_comm]
      have hsp1 := (add_sum_erase W2 d4 hv).symm
      have hsp2 := (add_sum_erase W2 (fun u => Nat.choose (d4 u) 2) hv).symm
      have hcer := card_erase_of_mem hv
      have hch4 : Nat.choose 4 2 = 6 := by decide
      rw [hv4] at hsp1 hsp2; rw [hch4] at hsp2; omega
    have hsum_ub : ∑ v ∈ W2, d4 v ≤ 2 * W2.card + W3.card := by
      have hu : W2 = W3 ∪ (W2 \ W3) := (union_sdiff_of_subset (filter_subset _ W2)).symm
      have hd : Disjoint W3 (W2 \ W3) := disjoint_sdiff
      have h1 : ∑ v ∈ W2, d4 v = ∑ v ∈ W3, d4 v + ∑ v ∈ W2 \ W3, d4 v := by
        conv_lhs => rw [hu]
        exact sum_union hd
      have h2 : ∑ v ∈ W3, d4 v = 3 * W3.card := by
        calc ∑ v ∈ W3, d4 v = ∑ _v ∈ W3, 3 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
          _ = 3 * W3.card := by simp [mul_comm]
      have h3 : ∑ v ∈ W2 \ W3, d4 v ≤ 2 * (W2 \ W3).card := by
        calc ∑ v ∈ W2 \ W3, d4 v ≤ ∑ _v ∈ W2 \ W3, 2 := sum_le_sum fun v hv => by
              have hvW2 := (mem_sdiff.mp hv).1; have hne3 : d4 v ≠ 3 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvW2, h⟩)
              have := hno4 v hvW2; omega
          _ = 2 * (W2 \ W3).card := by simp [mul_comm]
      have hW3sub : W3 ⊆ W2 := filter_subset _ W2
      have hcs := card_sdiff_of_subset hW3sub
      have hW3le : W3.card ≤ W2.card := card_le_card hW3sub
      omega
    omega
  -- Now take 3 distinct vertices x₁, x₂, x₃ ∈ W3: their 3-subsets B₁, B₂, B₃ of L4 (|L4| = 5) pairwise intersect in <= 1!
  -- By inclusion-exclusion on 3 sets of size 3 in a 5-set:
  -- |B₁ ∪ B₂| = 6 - |B₁ ∩ B₂| >= 5 => |B₁ ∪ B₂| = 5 and |B₁ ∩ B₂| = 1!
  -- Then B₃ ⊆ B₁ ∪ B₂ (size 5) has |B₃| = 3 <= |B₃ ∩ B₁| + |B₃ ∩ B₂| <= 1 + 1 = 2! CONTRADICTION!
  obtain ⟨s3, hs3sub, hs3card⟩ := exists_subset_card_eq hW3_ge3
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3card
  have hx1 : x₁ ∈ W3 := hs3sub (hs3eq ▸ mem_insert_self _ _)
  have hx2 : x₂ ∈ W3 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hx3 : x₃ ∈ W3 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  let B : Fin 13 → Finset (Finset (Fin 13)) := fun x => L4.filter fun b => x ∈ b
  have hB_inter : ∀ u v : Fin 13, u ≠ v → (B u ∩ B v).card ≤ 1 := fun u v huv => by
    by_contra hgt1
    obtain ⟨b₁, hb1, b₂, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < (B u ∩ B v).card)
    have h2le : 2 ≤ (b₁ ∩ b₂).card := by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hb1).1).2, (mem_filter.mp (mem_inter.mp hb2).1).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hb1).2).2, (mem_filter.mp (mem_inter.mp hb2).2).2⟩)))
      rw [card_pair huv] at this; exact this
    have := hlin b₁ (mem_filter.mp (mem_filter.mp (mem_inter.mp hb1).1).1).1
      b₂ (mem_filter.mp (mem_filter.mp (mem_inter.mp hb2).1).1).1 hb12
    omega
  have hB1 : (B x₁).card = 3 := (mem_filter.mp hx1).2
  have hB2 : (B x₂).card = 3 := (mem_filter.mp hx2).2
  have hB3 : (B x₃).card = 3 := (mem_filter.mp hx3).2
  have h12i := hB_inter x₁ x₂ h12
  have h13i := hB_inter x₁ x₃ h13
  have h23i := hB_inter x₂ x₃ h23
  have hu12_sub : B x₁ ∪ B x₂ ⊆ L4 := union_subset (filter_subset _ _) (filter_subset _ _)
  have hL4_5 : L4.card = 5 := hn4
  have hu12_card : (B x₁ ∪ B x₂).card = 5 := by
    have h1 := card_union_add_card_inter (B x₁) (B x₂)
    have h2 : (B x₁ ∪ B x₂).card ≤ 5 := (card_le_card hu12_sub).trans (by omega)
    omega
  have hu12_eq : B x₁ ∪ B x₂ = L4 := eq_of_subset_of_card_le hu12_sub (by omega)
  have hB3_sub : B x₃ ⊆ (B x₃ ∩ B x₁) ∪ (B x₃ ∩ B x₂) := fun b hb => by
    have hbU : b ∈ B x₁ ∪ B x₂ := hu12_eq.symm ▸ (mem_filter.mp hb).1
    rcases mem_union.mp hbU with h1 | h2
    · exact mem_union_left _ (mem_inter.mpr ⟨hb, h1⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hb, h2⟩)
  have hc3 := (card_le_card hB3_sub).trans (card_union_le _ _)
  rw [inter_comm (B x₃) (B x₁), inter_comm (B x₃) (B x₂)] at hc3
  omega

-- Helper: when |P| = 8 and n_4 = 5 (so |W0| = 0, |W1| = 8, |P^c| = 5), sum_{v ∈ P} d_3(v) >= 2*n_3 - 1!
lemma sum_d3_ge_of_P8 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (_hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (P : Finset (Fin 13))
    (hP_def : P = univ.filter fun v : Fin 13 => 7 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card)
    (hP8 : P.card = 8) :
    2 * (L.filter fun b => b.card = 3).card ≤
      (∑ v ∈ P, (L.filter fun b => b.card = 3 ∧ v ∈ b).card) + 1 := by
  let L4 := L.filter fun b => b.card = 4
  let L3_3 := L.filter fun b => b.card = 3
  let d4 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let d2 : Fin 13 → ℕ := fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  have hdeg : ∀ v : Fin 13, d2 v + 3 * d4 v + 2 * d3 v = 12 := fun v =>
    deg_eq_12_gen L hsize hlin hcov hb4 v
  have hP_d4 : ∀ v ∈ P, d4 v ≤ 1 := fun v hv => by
    rw [hP_def] at hv
    have h7 : 7 ≤ d2 v := (mem_filter.mp hv).2
    have := hdeg v; omega
  obtain ⟨hmag1, hmag2⟩ := magic_w0_w1_bound L hsize hlin hcov hb4
  let W0 := univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := univ.filter fun v : Fin 13 => d4 v = 1
  have h3w0w1 : 3 * W0.card + W1.card ≤ 9 := by
    change 6 * W0.card + 2 * W1.card + 2 * _ + 16 * L4.card = 78 + _ at hmag1
    change _ ≤ L4.card * (L4.card - 1) at hmag2
    have hL4_5 : L4.card = 5 := hn4
    rw [hL4_5] at hmag1 hmag2; omega
  have hP_sub : P ⊆ W0 ∪ W1 := fun v hv => by
    have := hP_d4 v hv
    by_cases h0 : d4 v = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h0⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ v, by omega⟩)
  have hP_le : P.card ≤ W0.card + W1.card := (card_le_card hP_sub).trans (card_union_le W0 W1)
  have hW0_0 : W0.card = 0 := by omega
  have hP_d4_eq1 : ∀ v ∈ P, d4 v = 1 := fun v hv => by
    have h1 := hP_d4 v hv
    have h0 : d4 v ≠ 0 := fun h => by
      have hpos : 0 < W0.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
    omega
  -- Now let Q = univ \ P: Q.card = 5, and sum_{b ∈ L4} (b ∩ Q).card = 20 - 8 = 12!
  let Q : Finset (Fin 13) := univ \ P
  have hQ5 : Q.card = 5 := by rw [card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_fin, hP8]
  have hsum_L4_Q : ∑ b ∈ L4, (b ∩ Q).card = 12 := by
    have hsum_all : ∑ b ∈ L4, (b ∩ P).card + ∑ b ∈ L4, (b ∩ Q).card = 20 := by
      have h1 : ∀ b ∈ L4, (b ∩ P).card + (b ∩ Q).card = 4 := fun b hb => by
        have hu : b = (b ∩ P) ∪ (b ∩ Q) := by
          ext v; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          by_cases hv : v ∈ P <;> simp [hv]
        have hd : Disjoint (b ∩ P) (b ∩ Q) := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        rw [← card_union_of_disjoint hd, ← hu]; exact (mem_filter.mp hb).2
      calc ∑ b ∈ L4, (b ∩ P).card + ∑ b ∈ L4, (b ∩ Q).card
          = ∑ b ∈ L4, ((b ∩ P).card + (b ∩ Q).card) := (sum_add_distrib).symm
        _ = ∑ _b ∈ L4, 4 := sum_congr rfl h1
        _ = 20 := by simp [show L4.card = 5 from hn4]
    have hsum_P : ∑ b ∈ L4, (b ∩ P).card = 8 := by
      have hdc : ∑ b ∈ L4, (b ∩ P).card = ∑ v ∈ P, d4 v := by
        calc ∑ b ∈ L4, (b ∩ P).card = ∑ b ∈ L4, ∑ v ∈ P, (if v ∈ b then 1 else 0) :=
              sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
          _ = ∑ v ∈ P, ∑ b ∈ L4, (if v ∈ b then 1 else 0) := sum_comm
          _ = ∑ v ∈ P, d4 v := sum_congr rfl fun v _ => by
              rw [sum_boole, Nat.cast_id]; congr 1; ext b; simp [L4, and_assoc]
      rw [hdc]
      calc ∑ v ∈ P, d4 v = ∑ _v ∈ P, 1 := sum_congr rfl hP_d4_eq1
        _ = 8 := by simp [hP8]
    omega
  -- Every b ∈ L4 covers choose (b ∩ Q).card 2 pairs of Q, and every b ∈ L3_3 covers choose (b ∩ Q).card 2 pairs of Q!
  -- All these 2-subsets of Q are pairwise disjoint (by linearity) inside Q.powersetCard 2 (card = choose 5 2 = 10)!
  let L3all := L4 ∪ L3_3
  have hL3_disj : Disjoint L4 L3_3 := disjoint_left.mpr fun b h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hpw : (L3all : Set (Finset (Fin 13))).PairwiseDisjoint fun b => (b ∩ Q).powersetCard 2 :=
    fun b₁ h1 b₂ h2 hne => disjoint_left.mpr fun p hp1 hp2 => by
      obtain ⟨hp1sub, hp1c⟩ := mem_powersetCard.mp hp1
      obtain ⟨hp2sub, _⟩ := mem_powersetCard.mp hp2
      have hsub : p ⊆ b₁ ∩ b₂ := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (hp1sub hx)).1, (mem_inter.mp (hp2sub hx)).1⟩
      have hc := card_le_card hsub
      have hb1L : b₁ ∈ L := by rcases mem_union.mp h1 with h | h <;> exact (mem_filter.mp h).1
      have hb2L : b₂ ∈ L := by rcases mem_union.mp h2 with h | h <;> exact (mem_filter.mp h).1
      have := hlin b₁ hb1L b₂ hb2L hne; omega
  have hsub_Q2 : L3all.biUnion (fun b => (b ∩ Q).powersetCard 2) ⊆ Q.powersetCard 2 :=
    biUnion_subset.mpr fun b _ p hp =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans inter_subset_right, (mem_powersetCard.mp hp).2⟩
  have htot_le10 : ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 + ∑ b ∈ L3_3, Nat.choose (b ∩ Q).card 2 ≤ 10 := by
    have hc := card_le_card hsub_Q2
    rw [card_biUnion hpw, sum_union hL3_disj, card_powersetCard, hQ5] at hc
    have hch52 : Nat.choose 5 2 = 10 := by decide
    have h1 : ∑ b ∈ L4, ((b ∩ Q).powersetCard 2).card = ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 :=
      sum_congr rfl fun b _ => card_powersetCard 2 _
    have h2 : ∑ b ∈ L3_3, ((b ∩ Q).powersetCard 2).card = ∑ b ∈ L3_3, Nat.choose (b ∩ Q).card 2 :=
      sum_congr rfl fun b _ => card_powersetCard 2 _
    omega
  -- By convexity: for every x ∈ {0, 1, 2, 3, 4}, choose x 2 + 3 >= 2 * x (actually 2*x - 3 <= choose x 2, wait:
  -- x=0: 0 >= -3; x=1: 0 >= -1; x=2: 1 >= 1; x=3: 3 >= 3; x=4: 6 >= 5!
  -- Sum over L4 (5 blocks, sum x = 12): sum choose(x, 2) >= 2*12 - 3*5 = 9!
  have hL4_ge9 : 9 ≤ ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 := by
    have h1 : ∀ b ∈ L4, 2 * (b ∩ Q).card ≤ 3 + Nat.choose (b ∩ Q).card 2 := fun b hb => by
      have hle4 : (b ∩ Q).card ≤ 4 := (card_le_card inter_subset_left).trans (by rw [(mem_filter.mp hb).2])
      interval_cases h : (b ∩ Q).card <;> decide
    have h2 : 2 * ∑ b ∈ L4, (b ∩ Q).card ≤ 3 * L4.card + ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 := by
      calc 2 * ∑ b ∈ L4, (b ∩ Q).card = ∑ b ∈ L4, 2 * (b ∩ Q).card := mul_sum L4 _ 2
        _ ≤ ∑ b ∈ L4, (3 + Nat.choose (b ∩ Q).card 2) := sum_le_sum h1
        _ = 3 * L4.card + ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 := by rw [sum_add_distrib]; simp [mul_comm]
    have hL4_5 : L4.card = 5 := hn4
    omega
  -- Therefore sum_{b ∈ L3_3} choose (b ∩ Q).card 2 <= 1!
  -- And for every b ∈ L3_3, (b ∩ Q).card <= 3, so (b ∩ Q).card <= 1 + choose (b ∩ Q).card 2!
  -- (x=0 -> 0<=1, x=1 -> 1<=1, x=2 -> 2<=2, x=3 -> 3<=4!)
  have hL3_Q_le : ∑ b ∈ L3_3, (b ∩ Q).card ≤ L3_3.card + 1 := by
    have h1 : ∀ b ∈ L3_3, (b ∩ Q).card ≤ 1 + Nat.choose (b ∩ Q).card 2 := fun b hb => by
      have hle3 : (b ∩ Q).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [(mem_filter.mp hb).2])
      interval_cases h : (b ∩ Q).card <;> decide
    have h2 : ∑ b ∈ L3_3, (b ∩ Q).card ≤ L3_3.card + ∑ b ∈ L3_3, Nat.choose (b ∩ Q).card 2 := by
      calc ∑ b ∈ L3_3, (b ∩ Q).card ≤ ∑ b ∈ L3_3, (1 + Nat.choose (b ∩ Q).card 2) := sum_le_sum h1
        _ = L3_3.card + ∑ b ∈ L3_3, Nat.choose (b ∩ Q).card 2 := by rw [sum_add_distrib]; simp
    omega
  -- Finally, sum_{v ∈ P} d3 v = sum_{b ∈ L3_3} (b ∩ P).card = 3 * L3_3.card - sum_{b ∈ L3_3} (b ∩ Q).card >= 2 * L3_3.card - 1!
  have hsum_P3 : ∑ v ∈ P, d3 v + ∑ b ∈ L3_3, (b ∩ Q).card = 3 * L3_3.card := by
    have hdc : ∑ b ∈ L3_3, (b ∩ P).card = ∑ v ∈ P, d3 v := by
      calc ∑ b ∈ L3_3, (b ∩ P).card = ∑ b ∈ L3_3, ∑ v ∈ P, (if v ∈ b then 1 else 0) :=
            sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
        _ = ∑ v ∈ P, ∑ b ∈ L3_3, (if v ∈ b then 1 else 0) := sum_comm
        _ = ∑ v ∈ P, d3 v := sum_congr rfl fun v _ => by
            rw [sum_boole, Nat.cast_id]; congr 1; ext b; simp [L3_3, and_assoc]
    rw [← hdc, ← sum_add_distrib]
    calc ∑ b ∈ L3_3, ((b ∩ P).card + (b ∩ Q).card)
        = ∑ _b ∈ L3_3, 3 := sum_congr rfl fun b hb => by
            have hu : b = (b ∩ P) ∪ (b ∩ Q) := by
              ext v; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
              by_cases hv : v ∈ P <;> simp [hv]
            have hd : Disjoint (b ∩ P) (b ∩ Q) := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
            rw [← card_union_of_disjoint hd, ← hu]; exact (mem_filter.mp hb).2
      _ = 3 * L3_3.card := by simp [mul_comm]
  change 2 * L3_3.card ≤ (∑ v ∈ P, d3 v) + 1
  omega

-- Helper: Lexicographic schedule minimizing (E_w, sum_{c in Heavy} |A c|, sum_{c in Light} (w c + |A c \ F|)^2)!
set_option maxHeartbeats 1200000 in
lemma exists_lex_schedule_k7 (L : Finset (Finset (Fin 13)))
    (S : Fin 7 → Finset (Fin 13))
    (P F : Finset (Fin 13))
    (need : Fin 13 → ℕ)
    (hfeas : ∀ v ∈ P, need v ≤ (univ.filter fun c : Fin 7 =>
      v ∉ S c ∧ 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card) :
    let w := fun c : Fin 7 => (S c).card
    let avail := fun (v : Fin 13) (c : Fin 7) =>
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
    ∃ A : Fin 7 → Finset (Fin 13),
      let W := fun c : Fin 7 => w c + (A c).card
      let Wnf := fun c : Fin 7 => w c + (A c \ F).card
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, v ∉ S c ∧ 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin 7 => v ∈ A c).card = need v) ∧
      (∀ c₁ c₂ : Fin 7, ∀ v ∈ A c₁, v ∉ S c₂ → v ∉ A c₂ → 1 ≤ avail v c₂ →
        W c₁ ≤ W c₂ + 1 ∧
        (6 ≤ w c₁ → w c₂ ≤ 4 → W c₁ ≤ W c₂) ∧
        (w c₁ ≤ 4 → w c₂ ≤ 4 → W c₁ = W c₂ + 1 → v ∉ F → Wnf c₁ ≤ Wnf c₂ + 1)) ∧
      (∀ c₁ c₂ : Fin 7, w c₁ ≤ 4 → w c₂ ≤ 4 →
        ∀ v ∈ A c₁, v ∉ F → v ∉ S c₂ → v ∉ A c₂ → 1 ≤ avail v c₂ →
        ∀ f ∈ A c₂, f ∈ F → f ∉ S c₁ → f ∉ A c₁ → 1 ≤ avail f c₁ →
        Wnf c₁ ≤ Wnf c₂ + 1) := by
  intro w avail
  let ValidP : (Fin 7 → Finset (Fin 13)) → Prop := fun A =>
    (∀ c, A c ⊆ P) ∧
    (∀ c, ∀ v ∈ A c, v ∉ S c ∧ 1 ≤ avail v c) ∧
    (∀ v ∈ P, (univ.filter fun c : Fin 7 => v ∈ A c).card = need v)
  have hVne : ∃ A0, ValidP A0 := by
    have hch : ∀ v ∈ P, ∃ Cs ⊆ (univ.filter fun c : Fin 7 => v ∉ S c ∧ 1 ≤ avail v c), Cs.card = need v :=
      fun v hv => exists_subset_card_eq (hfeas v hv)
    let Cset : Fin 13 → Finset (Fin 7) := fun v => if h : v ∈ P then (hch v h).choose else ∅
    let A0 : Fin 7 → Finset (Fin 13) := fun c => P.filter fun v => c ∈ Cset v
    refine ⟨A0, fun c => filter_subset _ P, ?_, ?_⟩
    · intro c v hv
      obtain ⟨hvP, hvc⟩ := mem_filter.mp hv
      dsimp only [Cset] at hvc; rw [dif_pos hvP] at hvc
      exact (mem_filter.mp ((hch v hvP).choose_spec.1 hvc)).2
    · intro v hvP
      have hset : (univ.filter fun c : Fin 7 => v ∈ A0 c) = Cset v := by
        ext c; simp only [A0, mem_filter, mem_univ, true_and, hvP]
      rw [hset]; dsimp only [Cset]; rw [dif_pos hvP]; exact (hch v hvP).choose_spec.2
  let E_w : (Fin 7 → Finset (Fin 13)) → ℕ := fun A => ∑ c : Fin 7, (w c + (A c).card) ^ 2
  let sumH : (Fin 7 → Finset (Fin 13)) → ℕ := fun A => ∑ c ∈ univ.filter (fun c : Fin 7 => 6 ≤ w c), (A c).card
  let E_nf : (Fin 7 → Finset (Fin 13)) → ℕ := fun A => ∑ c ∈ univ.filter (fun c : Fin 7 => w c ≤ 4), (w c + (A c \ F).card) ^ 2
  let obj : (Fin 7 → Finset (Fin 13)) → ℕ := fun A => 10000000 * E_w A + 10000 * sumH A + E_nf A
  have hex_n : ∃ n : ℕ, ∃ A, ValidP A ∧ obj A = n := by
    obtain ⟨A0, hA0⟩ := hVne; exact ⟨obj A0, A0, hA0, rfl⟩
  obtain ⟨A, hAV, hAobj⟩ := Nat.find_spec hex_n
  have hAmin : ∀ A', ValidP A' → obj A ≤ obj A' := fun A' hA' => by
    rw [hAobj]; exact Nat.find_min' hex_n ⟨A', hA', rfl⟩
  obtain ⟨hAsub, hAval, hAdeg⟩ := hAV
  have hEnf_lt : ∀ A' : Fin 7 → Finset (Fin 13), E_nf A' < 10000 := fun A' => by
    have h1 : ∀ c ∈ univ.filter (fun c : Fin 7 => w c ≤ 4), (w c + (A' c \ F).card) ^ 2 ≤ 300 := fun c hc => by
      have hw4 := (mem_filter.mp hc).2
      have hle13 : (A' c \ F).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      nlinarith
    have h2 : E_nf A' ≤ 300 * (univ.filter fun c : Fin 7 => w c ≤ 4).card := by
      calc E_nf A' ≤ ∑ _c ∈ univ.filter (fun c : Fin 7 => w c ≤ 4), 300 := sum_le_sum h1
        _ = 300 * (univ.filter fun c : Fin 7 => w c ≤ 4).card := by simp [mul_comm]
    have h3 : (univ.filter fun c : Fin 7 => w c ≤ 4).card ≤ 7 :=
      (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    omega
  have hsumH_lt : ∀ A' : Fin 7 → Finset (Fin 13), 10000 * sumH A' + E_nf A' < 10000000 := fun A' => by
    have h1 : sumH A' ≤ 13 * 7 := by
      have h2 : sumH A' ≤ ∑ _c ∈ univ.filter (fun c : Fin 7 => 6 ≤ w c), 13 :=
        sum_le_sum fun c _ => (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      have h3 : (univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ 7 :=
        (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      simp only [sum_const, smul_eq_mul] at h2; omega
    have h4 := hEnf_lt A'
    omega
  refine ⟨A, hAsub, hAval, hAdeg, ?_, ?_⟩
  · -- Single-vertex move v from c₁ to c₂
    intro c₁ c₂ v hv1 hvS2 hvA2 hav2
    have hne : c₁ ≠ c₂ := fun h => hvA2 (h ▸ hv1)
    let A' : Fin 7 → Finset (Fin 13) := fun c =>
      if c = c₁ then (A c₁).erase v else if c = c₂ then insert v (A c₂) else A c
    have hA'V : ValidP A' := by
      refine ⟨?_, ?_, ?_⟩
      · intro c; dsimp only [A']; split_ifs with h1 h2
        · exact (erase_subset v _).trans (hAsub c₁)
        · exact insert_subset (hAsub c₁ hv1) (hAsub c₂)
        · exact hAsub c
      · intro c u hu; dsimp only [A'] at hu; split_ifs at hu with h1 h2
        · rw [h1]; exact hAval c₁ u (mem_of_mem_erase hu)
        · rw [h2]; rcases mem_insert.mp hu with rfl | hu2
          · exact ⟨hvS2, hav2⟩
          · exact hAval c₂ u hu2
        · exact hAval c u hu
      · intro u huP
        by_cases huv : u = v
        · subst huv
          have hset : (univ.filter fun c : Fin 7 => u ∈ A' c) =
              insert c₂ ((univ.filter fun c : Fin 7 => u ∈ A c).erase c₁) := by
            ext c; simp only [A', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
            by_cases h1 : c = c₁
            · subst h1; simp [hne]
            · by_cases h2 : c = c₂
              · subst h2; simp [hne.symm]
              · simp [h1, h2]
          have hc1_mem : c₁ ∈ univ.filter fun c : Fin 7 => u ∈ A c := mem_filter.mpr ⟨mem_univ _, hv1⟩
          rw [hset, card_insert_of_notMem (by simp [hvA2]), card_erase_add_one hc1_mem]
          exact hAdeg u huP
        · have hset : (univ.filter fun c : Fin 7 => u ∈ A' c) = (univ.filter fun c : Fin 7 => u ∈ A c) := by
            ext c; simp only [A', mem_filter, mem_univ, true_and]
            split_ifs with h1 h2
            · simp [h1, huv]
            · simp [h2, huv]
            · rfl
          rw [hset]; exact hAdeg u huP
    have hmin := hAmin A' hA'V
    have hA'c1 : (A' c₁).card + 1 = (A c₁).card := by
      dsimp only [A']; rw [if_pos rfl, card_erase_add_one hv1]
    have hA'c2 : (A' c₂).card = (A c₂).card + 1 := by
      dsimp only [A']; rw [if_neg hne.symm, if_pos rfl, card_insert_of_notMem hvA2]
    have hEw_rel := sum_update_two (fun c => (w c + (A c).card) ^ 2) (fun c => (w c + (A' c).card) ^ 2)
      c₁ c₂ hne (fun c h1 h2 => by dsimp only [A']; rw [if_neg h1, if_neg h2])
    have hle1 : w c₁ + (A c₁).card ≤ w c₂ + (A c₂).card + 1 := by
      by_contra hgt
      have hlt_Ew : E_w A' < E_w A := by
        dsimp only [E_w]; nlinarith
      have hlt1 := hsumH_lt A'
      dsimp only [obj] at hmin; omega
    refine ⟨hle1, ?_, ?_⟩
    · intro hw1 hw2
      by_contra hgt
      change ¬ (w c₁ + (A c₁).card ≤ w c₂ + (A c₂).card) at hgt
      have hEqW : w c₁ + (A c₁).card = w c₂ + (A c₂).card + 1 := by omega
      have hEw_eq : E_w A' = E_w A := by dsimp only [E_w]; nlinarith
      have hsumH_rel : sumH A' + 1 = sumH A := by
        have hrel := sum_update_two
          (fun c => if 6 ≤ w c then (A c).card else 0)
          (fun c => if 6 ≤ w c then (A' c).card else 0) c₁ c₂ hne
          (fun c h1 h2 => by dsimp only [A']; rw [if_neg h1, if_neg h2])
        have h1 : sumH A = ∑ c : Fin 7, if 6 ≤ w c then (A c).card else 0 := sum_filter _ _
        have h2 : sumH A' = ∑ c : Fin 7, if 6 ≤ w c then (A' c).card else 0 := sum_filter _ _
        rw [if_pos hw1, if_pos hw1, if_neg (by omega : ¬ 6 ≤ w c₂), if_neg (by omega : ¬ 6 ≤ w c₂)] at hrel
        omega
      have hlt2 := hEnf_lt A'
      dsimp only [obj] at hmin; omega
    · intro hw1 hw2 hEqW hvnF
      have hEw_eq : E_w A' = E_w A := by dsimp only [E_w]; nlinarith
      have hsumH_eq : sumH A' = sumH A := by
        refine sum_congr rfl fun c hc => ?_
        have h6 := (mem_filter.mp hc).2
        dsimp only [A']; rw [if_neg (fun h => by subst h; omega), if_neg (fun h => by subst h; omega)]
      have hnf1 : (A' c₁ \ F).card + 1 = (A c₁ \ F).card := by
        have heq : A' c₁ \ F = (A c₁ \ F).erase v := by
          ext x; dsimp only [A']; rw [if_pos rfl]; simp only [mem_sdiff, mem_erase]; tauto
        rw [heq, card_erase_add_one (mem_sdiff.mpr ⟨hv1, hvnF⟩)]
      have hnf2 : (A' c₂ \ F).card = (A c₂ \ F).card + 1 := by
        have heq : A' c₂ \ F = insert v (A c₂ \ F) := by
          ext x; dsimp only [A']; rw [if_neg hne.symm, if_pos rfl]; simp only [mem_sdiff, mem_insert]
          constructor
          · rintro ⟨rfl | hx2, hxnF⟩; exact Or.inl rfl; exact Or.inr ⟨hx2, hxnF⟩
          · rintro (rfl | ⟨hx2, hxnF⟩); exact ⟨Or.inl rfl, hvnF⟩; exact ⟨Or.inr hx2, hxnF⟩
        rw [heq, card_insert_of_notMem (fun h => hvA2 (mem_sdiff.mp h).1)]
      have hEnf_rel := sum_update_two
        (fun c => if w c ≤ 4 then (w c + (A c \ F).card) ^ 2 else 0)
        (fun c => if w c ≤ 4 then (w c + (A' c \ F).card) ^ 2 else 0) c₁ c₂ hne
        (fun c h1 h2 => by dsimp only [A']; rw [if_neg h1, if_neg h2])
      have h1 : E_nf A = ∑ c : Fin 7, if w c ≤ 4 then (w c + (A c \ F).card) ^ 2 else 0 := sum_filter _ _
      have h2 : E_nf A' = ∑ c : Fin 7, if w c ≤ 4 then (w c + (A' c \ F).card) ^ 2 else 0 := sum_filter _ _
      rw [if_pos hw1, if_pos hw1, if_pos hw2, if_pos hw2] at hEnf_rel
      by_contra hgt
      change ¬ (w c₁ + (A c₁ \ F).card ≤ w c₂ + (A c₂ \ F).card + 1) at hgt
      have hlt_nf : E_nf A' < E_nf A := by nlinarith
      dsimp only [obj] at hmin; omega
  · -- Pair swap swap2 between two light colors c₁, c₂: v ∈ A c₁ \ F <-> f ∈ A c₂ ∩ F
    intro c₁ c₂ hw1 hw2 v hv1 hvnF hvS2 hvA2 hav2 f hf2 hfF hfS1 hfA1 haf1
    have hne : c₁ ≠ c₂ := fun h => hvA2 (h ▸ hv1)
    have hvf : v ≠ f := fun h => hvnF (h ▸ hfF)
    let A' : Fin 7 → Finset (Fin 13) := fun c =>
      if c = c₁ then insert f ((A c₁).erase v)
      else if c = c₂ then insert v ((A c₂).erase f)
      else A c
    have hA'V : ValidP A' := by
      refine ⟨?_, ?_, ?_⟩
      · intro c; dsimp only [A']; split_ifs with h1 h2
        · exact insert_subset (hAsub c₂ hf2) ((erase_subset v _).trans (hAsub c₁))
        · exact insert_subset (hAsub c₁ hv1) ((erase_subset f _).trans (hAsub c₂))
        · exact hAsub c
      · intro c u hu; dsimp only [A'] at hu; split_ifs at hu with h1 h2
        · rw [h1]; rcases mem_insert.mp hu with rfl | hu1
          · exact ⟨hfS1, haf1⟩
          · exact hAval c₁ u (mem_of_mem_erase hu1)
        · rw [h2]; rcases mem_insert.mp hu with rfl | hu2
          · exact ⟨hvS2, hav2⟩
          · exact hAval c₂ u (mem_of_mem_erase hu2)
        · exact hAval c u hu
      · intro u huP
        by_cases huv : u = v
        · subst huv
          have hset : (univ.filter fun c : Fin 7 => u ∈ A' c) =
              insert c₂ ((univ.filter fun c : Fin 7 => u ∈ A c).erase c₁) := by
            ext c; simp only [A', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
            by_cases h1 : c = c₁
            · subst h1; simp [hne, hvf]
            · by_cases h2 : c = c₂
              · subst h2; simp [hne.symm]
              · simp [h1, h2]
          have hc1_mem : c₁ ∈ univ.filter fun c : Fin 7 => u ∈ A c := mem_filter.mpr ⟨mem_univ _, hv1⟩
          rw [hset, card_insert_of_notMem (by simp [hvA2]), card_erase_add_one hc1_mem]
          exact hAdeg u huP
        · by_cases huf : u = f
          · subst huf
            have hset : (univ.filter fun c : Fin 7 => u ∈ A' c) =
                insert c₁ ((univ.filter fun c : Fin 7 => u ∈ A c).erase c₂) := by
              ext c; simp only [A', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
              by_cases h1 : c = c₁
              · subst h1; simp
              · by_cases h2 : c = c₂
                · subst h2; simp [hne.symm, hvf.symm]
                · simp [h1, h2]
            have hc2_mem : c₂ ∈ univ.filter fun c : Fin 7 => u ∈ A c := mem_filter.mpr ⟨mem_univ _, hf2⟩
            rw [hset, card_insert_of_notMem (by simp [hfA1]), card_erase_add_one hc2_mem]
            exact hAdeg u huP
          · have hset : (univ.filter fun c : Fin 7 => u ∈ A' c) = (univ.filter fun c : Fin 7 => u ∈ A c) := by
              ext c; simp only [A', mem_filter, mem_univ, true_and]
              split_ifs with h1 h2
              · simp [h1, huv, huf]
              · simp [h2, huv, huf]
              · rfl
            rw [hset]; exact hAdeg u huP
    have hmin := hAmin A' hA'V
    have hA'c1 : (A' c₁).card = (A c₁).card := by
      dsimp only [A']; rw [if_pos rfl, card_insert_of_notMem (fun h => hfA1 (mem_of_mem_erase h)), card_erase_add_one hv1]
    have hA'c2 : (A' c₂).card = (A c₂).card := by
      dsimp only [A']; rw [if_neg hne.symm, if_pos rfl, card_insert_of_notMem (fun h => hvA2 (mem_of_mem_erase h)), card_erase_add_one hf2]
    have hEw_eq : E_w A' = E_w A := by
      refine sum_congr rfl fun c _ => ?_
      by_cases h1 : c = c₁
      · subst h1; rw [hA'c1]
      · by_cases h2 : c = c₂
        · subst h2; rw [hA'c2]
        · dsimp only [A']; rw [if_neg h1, if_neg h2]
    have hsumH_eq : sumH A' = sumH A := by
      refine sum_congr rfl fun c hc => ?_
      have h6 := (mem_filter.mp hc).2
      dsimp only [A']; rw [if_neg (fun h => by subst h; omega), if_neg (fun h => by subst h; omega)]
    have hnf1 : (A' c₁ \ F).card + 1 = (A c₁ \ F).card := by
      have heq : A' c₁ \ F = (A c₁ \ F).erase v := by
        ext x; dsimp only [A']; rw [if_pos rfl]; simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxv, hx1⟩, hxnF⟩
          · exact absurd hfF hxnF
          · exact ⟨hxv, hx1, hxnF⟩
        · rintro ⟨hxv, hx1, hxnF⟩; exact ⟨Or.inr ⟨hxv, hx1⟩, hxnF⟩
      rw [heq, card_erase_add_one (mem_sdiff.mpr ⟨hv1, hvnF⟩)]
    have hnf2 : (A' c₂ \ F).card = (A c₂ \ F).card + 1 := by
      have heq : A' c₂ \ F = insert v (A c₂ \ F) := by
        ext x; dsimp only [A']; rw [if_neg hne.symm, if_pos rfl]; simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hx2⟩, hxnF⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx2, hxnF⟩
        · rintro (rfl | ⟨hx2, hxnF⟩)
          · exact ⟨Or.inl rfl, hvnF⟩
          · exact ⟨Or.inr ⟨fun h => hxnF (h ▸ hfF), hx2⟩, hxnF⟩
      rw [heq, card_insert_of_notMem (fun h => hvA2 (mem_sdiff.mp h).1)]
    have hEnf_rel := sum_update_two
      (fun c => if w c ≤ 4 then (w c + (A c \ F).card) ^ 2 else 0)
      (fun c => if w c ≤ 4 then (w c + (A' c \ F).card) ^ 2 else 0) c₁ c₂ hne
      (fun c h1 h2 => by dsimp only [A']; rw [if_neg h1, if_neg h2])
    have h1 : E_nf A = ∑ c : Fin 7, if w c ≤ 4 then (w c + (A c \ F).card) ^ 2 else 0 := sum_filter _ _
    have h2 : E_nf A' = ∑ c : Fin 7, if w c ≤ 4 then (w c + (A' c \ F).card) ^ 2 else 0 := sum_filter _ _
    rw [if_pos hw1, if_pos hw1, if_pos hw2, if_pos hw2] at hEnf_rel
    by_contra hgt
    change ¬ (w c₁ + (A c₁ \ F).card ≤ w c₂ + (A c₂ \ F).card + 1) at hgt
    have hlt_nf : E_nf A' < E_nf A := by nlinarith
    dsimp only [obj] at hmin; omega


end E19L1H1Core

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-- `H1`: `n = 13`, `n_4 = 5`, `7 ≤ |L_3| ≤ 9` (`2 ≤ n_3 ≤ 4`), `¬ ∃ 6-col`, `∃ 7-col`. -/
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
  7 ≤ L3.card → L3.card ≤ 9 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H2`: `n = 13`, `n_4 = 5`, `10 ≤ |L_3| ≤ 11` (`5 ≤ n_3 ≤ 6`), `¬ ∃ 6-col`, `∃ 7-col`. -/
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
  10 ≤ L3.card → L3.card ≤ 11 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7
  by_cases hle : (L.filter fun b => 3 ≤ b.card).card ≤ 9
  · exact h1 L hsize hlin hcov hMcore hL3lo hle hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7
  · exact h2 L hsize hlin hcov hMcore (by omega) hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1

end
