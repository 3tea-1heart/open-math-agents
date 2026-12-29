import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1

-- Proof ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1.H3:
-- Given a finite graph G with k ≥ 3, a proper k-coloring c of G - v, and the
-- property that every proper k-coloring of G - u is bijective on N(u):
--   1. By sliding the hole along walks from v, every vertex u in the connected
--      component C of v has degree k.
--   2. G[C] is not k-colorable (else replacing c on C violates bijectivity at v).
--   3. By Brooks' theorem (Lovász's proof: unified BFS greedy coloring from a
--      precolored set P toward a root r, cut-vertex splitting, and cherry
--      coloring via 3-connectivity or two minimal 2-cut components), every
--      finite connected k-regular graph (k ≥ 3) that is not complete is k-colorable.
--   4. Hence G[C] is complete, so G.IsClique (G.neighborSet v).
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H3

open SimpleGraph Finset
open scoped Classical

private lemma card_neighborSet_eq_of_bij {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {u : V} {f : V → Fin k}
    (hb : Function.Bijective (fun a : G.neighborSet u => f a.val)) :
    (G.neighborSet u).ncard = k := by
  let : Fintype V := Fintype.ofFinite V
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Fintype.card_of_bijective hb, Fintype.card_fin]

private lemma slide_hole {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hbij : ∀ (u : V) (f : V → Fin k), (∀ a b, a ≠ u → b ≠ u → G.Adj a b → f a ≠ f b) →
      Function.Bijective (fun a : G.neighborSet u => f a.val))
    {u w : V} (hadj : G.Adj u w) {f : V → Fin k}
    (hf : ∀ a b, a ≠ u → b ≠ u → G.Adj a b → f a ≠ f b) :
    ∃ f' : V → Fin k, ∀ a b, a ≠ w → b ≠ w → G.Adj a b → f' a ≠ f' b := by
  have hb := hbij u f hf
  refine ⟨Function.update f u (f w), ?_⟩
  intro a b ha hb' hab
  by_cases hau : a = u
  · rw [hau]
    have hbu : b ≠ u := hab.ne' ∘ (hau ▸ id)
    simp only [Function.update_self, Function.update_of_ne hbu]
    intro heq
    have hab' : G.Adj u b := hau ▸ hab
    have hsub : (⟨w, hadj⟩ : G.neighborSet u) = ⟨b, hab'⟩ := hb.1 heq
    exact hb' (congrArg Subtype.val hsub).symm
  · by_cases hbu : b = u
    · rw [hbu]
      simp only [Function.update_of_ne hau, Function.update_self]
      intro heq
      have hab' : G.Adj u a := (hbu ▸ hab).symm
      have hsub : (⟨a, hab'⟩ : G.neighborSet u) = ⟨w, hadj⟩ := hb.1 heq
      exact ha (congrArg Subtype.val hsub)
    · simp only [Function.update_of_ne hau, Function.update_of_ne hbu]
      exact hf a b hau hbu hab

    -- Delete unused exists_coloring_of_reachable & isComp & exists_good_of_sep later if flagged.

private lemma exists_coloring_of_walk {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hbij : ∀ (u : V) (f : V → Fin k), (∀ a b, a ≠ u → b ≠ u → G.Adj a b → f a ≠ f b) →
      Function.Bijective (fun a : G.neighborSet u => f a.val))
    {v u : V} (p : G.Walk v u) :
    ∀ {c : V → Fin k}, (∀ a b, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b) →
      ∃ f : V → Fin k, ∀ a b, a ≠ u → b ≠ u → G.Adj a b → f a ≠ f b := by
  induction p with
  | nil => intro c hc; exact ⟨c, hc⟩
  | @cons a b _ hab _ ih =>
    intro c hc
    obtain ⟨f, hf⟩ := slide_hole hbij hab hc
    exact ih hf

-- Unified BFS greedy coloring: extend a proper coloring f0 on P to all of W
-- when H[Pᶜ] is connected and the root r ∈ Pᶜ has fewer than k colors/uncolored neighbors.
private lemma colorable_of_precolor {W : Type} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hdeg : ∀ u : W, (H.neighborFinset u).card ≤ k)
    (P : Set W) (f0 : W → Fin k)
    (hf0 : ∀ a b : W, a ∈ P → b ∈ P → H.Adj a b → f0 a ≠ f0 b)
    (r : W) (hr : r ∉ P)
    (hconn : (H.induce Pᶜ).Connected)
    (hroot : ((H.neighborFinset r).filter (· ∈ P) |>.image f0).card +
             ((H.neighborFinset r).filter (· ∉ P)).card < k) :
    H.Colorable k := by
  let Q := (Pᶜ : Set W)
  let G' : SimpleGraph Q := H.induce Q
  let r' : Q := ⟨r, hr⟩
  let d : Q → ℕ := fun u => G'.dist r' u
  let M : ℕ := (Finset.univ.image d).max' (Finset.image_nonempty.mpr ⟨r', Finset.mem_univ r'⟩)
  have hleM : ∀ u : Q, d u ≤ M := fun u =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem d (Finset.mem_univ u))
  -- Invariant: colored set is C(m) = {u | u ∈ P ∨ ∃ h : u ∈ Q, m ≤ d ⟨u, h⟩}
  let colored : ℕ → W → Prop := fun m u => u ∈ P ∨ ∃ h : u ∈ Q, m ≤ d ⟨u, h⟩
  have hdesc : ∀ t : ℕ, ∃ f : W → Fin k,
      (∀ u ∈ P, f u = f0 u) ∧
      (∀ a b : W, colored (M + 1 - t) a → colored (M + 1 - t) b → H.Adj a b → f a ≠ f b) := by
    intro t
    induction t with
    | zero =>
      refine ⟨f0, fun _ _ => rfl, fun a b ha hb hab => ?_⟩
      have haP : a ∈ P := by
        rcases ha with ha | ⟨hq, hge⟩
        · exact ha
        · have := hleM ⟨a, hq⟩; omega
      have hbP : b ∈ P := by
        rcases hb with hb | ⟨hq, hge⟩
        · exact hb
        · have := hleM ⟨b, hq⟩; omega
      exact hf0 a b haP hbP hab
    | succ t ih =>
      obtain ⟨f, hfeq, hf⟩ := ih
      let m := M + 1 - (t + 1)
      by_cases hm_eq : m = M + 1 - t
      · exact ⟨f, hfeq, by intro a b ha hb; exact hf a b (hm_eq ▸ ha) (hm_eq ▸ hb)⟩
      have hm_lt : M + 1 - t = m + 1 := by omega
      have hlayer : ∀ S : Finset Q, (∀ u ∈ S, d u = m) →
          ∃ g : W → Fin k,
            (∀ u ∈ P, g u = f0 u) ∧
            (∀ a b : W, (colored (m + 1) a ∨ ∃ h : a ∈ Q, (⟨a, h⟩ : Q) ∈ S) →
                        (colored (m + 1) b ∨ ∃ h : b ∈ Q, (⟨b, h⟩ : Q) ∈ S) →
                        H.Adj a b → g a ≠ g b) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          refine ⟨f, hfeq, fun a b ha hb hab => ?_⟩
          have ha' : colored (M + 1 - t) a := by
            rcases ha with ha | ⟨_, h⟩
            · exact hm_lt ▸ ha
            · exact absurd h (Finset.notMem_empty _)
          have hb' : colored (M + 1 - t) b := by
            rcases hb with hb | ⟨_, h⟩
            · exact hm_lt ▸ hb
            · exact absurd h (Finset.notMem_empty _)
          exact hf a b ha' hb' hab
        | @insert x S hx ihS =>
          intro hS
          obtain ⟨g, hgeq, hg⟩ := ihS (fun u hu => hS u (Finset.mem_insert_of_mem hu))
          have hdx : d x = m := hS x (Finset.mem_insert_self x S)
          let dom : W → Prop := fun w => colored (m + 1) w ∨ ∃ h : w ∈ Q, (⟨w, h⟩ : Q) ∈ S
          let used : Finset (Fin k) := ((H.neighborFinset x.val).filter dom).image g
          have hused_lt : used.card < k := by
            by_cases hxr : x = r'
            · have hsub : used ⊆ ((H.neighborFinset r).filter (· ∈ P)).image f0 ∪
                  ((H.neighborFinset r).filter (· ∉ P)).image g := by
                intro col hcol
                obtain ⟨w, hw, rfl⟩ := mem_image.mp hcol
                have hwn : w ∈ H.neighborFinset r := by
                  have := (mem_filter.mp hw).1
                  rwa [hxr] at this
                by_cases hwP : w ∈ P
                · exact mem_union_left _ (mem_image.mpr ⟨w, mem_filter.mpr ⟨hwn, hwP⟩, (hgeq w hwP).symm⟩)
                · exact mem_union_right _ (mem_image.mpr ⟨w, mem_filter.mpr ⟨hwn, hwP⟩, rfl⟩)
              calc used.card
                  ≤ (((H.neighborFinset r).filter (· ∈ P)).image f0 ∪
                      ((H.neighborFinset r).filter (· ∉ P)).image g).card := card_le_card hsub
                _ ≤ (((H.neighborFinset r).filter (· ∈ P)).image f0).card +
                    (((H.neighborFinset r).filter (· ∉ P)).image g).card := card_union_le _ _
                _ ≤ (((H.neighborFinset r).filter (· ∈ P)).image f0).card +
                    ((H.neighborFinset r).filter (· ∉ P)).card := Nat.add_le_add_left card_image_le _
                _ < k := hroot
            · have hpos : 0 < G'.dist x r' := hconn.pos_dist_of_ne hxr
              obtain ⟨p, hp⟩ := (hconn x r').exists_walk_length_eq_dist
              cases p with
              | nil => exact absurd rfl hxr
              | @cons _ y _ hxy q =>
                have hdy : d y < m := by
                  have h1 : G'.dist y r' ≤ q.length := SimpleGraph.dist_le q
                  have h2 : G'.dist x r' = q.length + 1 := by simpa using hp.symm
                  have h3 : d y = G'.dist y r' := G'.dist_comm
                  have h4 : d x = G'.dist x r' := G'.dist_comm
                  omega
                have hy_in : y.val ∈ H.neighborFinset x.val := (mem_neighborFinset _ _ _).mpr hxy
                have hy_not : y.val ∉ (H.neighborFinset x.val).filter dom := by
                  intro hy
                  rcases (mem_filter.mp hy).2 with (hyP | ⟨hq, hge⟩) | ⟨hq, hyS⟩
                  · exact y.property hyP
                  · have : d y = d ⟨y.val, hq⟩ := rfl
                    omega
                  · have := hS ⟨y.val, hq⟩ (Finset.mem_insert_of_mem hyS)
                    have h1 : d ⟨y.val, hq⟩ = d y := rfl
                    omega
                have hss : (H.neighborFinset x.val).filter dom ⊂ H.neighborFinset x.val :=
                  Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun heq => by
                    have hmem : y.val ∈ (H.neighborFinset x.val).filter dom := heq.symm ▸ hy_in
                    exact hy_not hmem⟩
                exact (Finset.card_image_le (f := g)).trans_lt ((card_lt_card hss).trans_le (hdeg x.val))
          obtain ⟨col, hcol⟩ : ∃ col : Fin k, col ∉ used := by
            by_contra h
            push Not at h
            have : (Finset.univ : Finset (Fin k)).card ≤ used.card := card_le_card (fun c _ => h c)
            rw [card_univ, Fintype.card_fin] at this
            omega
          refine ⟨Function.update g x.val col, ?_, ?_⟩
          · intro u huP
            have hux : u ≠ x.val := fun heq => x.property (heq ▸ huP)
            rw [Function.update_of_ne hux]
            exact hgeq u huP
          · intro a b ha hb hab
            have mem_dom_of_ne : ∀ w, (colored (m + 1) w ∨ ∃ h : w ∈ Q, (⟨w, h⟩ : Q) ∈ insert x S) →
                w ≠ x.val → dom w := by
              intro w hw hwx
              rcases hw with hw | ⟨hwQ, hwS⟩
              · exact Or.inl hw
              · rcases mem_insert.mp hwS with heq | hwS'
                · exact absurd (congrArg Subtype.val heq) hwx
                · exact Or.inr ⟨hwQ, hwS'⟩
            by_cases hax : a = x.val
            · subst hax
              have hbx : b ≠ x.val := hab.ne'
              rw [Function.update_self, Function.update_of_ne hbx]
              intro heq
              exact hcol (mem_image.mpr ⟨b, mem_filter.mpr
                ⟨(mem_neighborFinset _ _ _).mpr hab, mem_dom_of_ne b hb hbx⟩, heq.symm⟩)
            · by_cases hbx : b = x.val
              · subst hbx
                rw [Function.update_of_ne hax, Function.update_self]
                intro heq
                exact hcol (mem_image.mpr ⟨a, mem_filter.mpr
                  ⟨(mem_neighborFinset _ _ _).mpr hab.symm, mem_dom_of_ne a ha hax⟩, heq⟩)
              · rw [Function.update_of_ne hax, Function.update_of_ne hbx]
                exact hg a b (mem_dom_of_ne a ha hax) (mem_dom_of_ne b hb hbx) hab
      let L : Finset Q := Finset.univ.filter fun u => d u = m
      obtain ⟨g, hgeq, hg⟩ := hlayer L (fun u hu => (mem_filter.mp hu).2)
      refine ⟨g, hgeq, fun a b ha hb hab => ?_⟩
      have lift : ∀ w, colored m w → colored (m + 1) w ∨ ∃ h : w ∈ Q, (⟨w, h⟩ : Q) ∈ L := by
        intro w hw
        rcases hw with hwP | ⟨hwQ, hge⟩
        · exact Or.inl (Or.inl hwP)
        · by_cases h : d ⟨w, hwQ⟩ = m
          · exact Or.inr ⟨hwQ, mem_filter.mpr ⟨mem_univ _, h⟩⟩
          · exact Or.inl (Or.inr ⟨hwQ, by omega⟩)
      exact hg a b (lift a ha) (lift b hb) hab
  obtain ⟨f, _, hf⟩ := hdesc (M + 1)
  refine ⟨⟨f, fun {a b} hab => hf a b ?_ ?_ hab⟩⟩
  · by_cases h : a ∈ P
    · exact Or.inl h
    · exact Or.inr ⟨h, by simp⟩
  · by_cases h : b ∈ P
    · exact Or.inl h
    · exact Or.inr ⟨h, by simp⟩

private lemma colorable_of_deg_lt {W : Type} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hconn : H.Connected) (hdeg : ∀ u : W, (H.neighborFinset u).card ≤ k)
    {r : W} (hr : (H.neighborFinset r).card < k) :
    H.Colorable k := by
  have hk : 0 < k := (Nat.zero_le _).trans_lt hr
  have hc' : (H.induce (∅ : Set W)ᶜ).Connected :=
    @SimpleGraph.Connected.mk _ _ (fun a b => by
      obtain ⟨p⟩ := hconn a.val b.val
      exact ⟨p.induce (∅ : Set W)ᶜ (fun _ _ => by simp)⟩) ⟨⟨r, by simp⟩⟩
  exact colorable_of_precolor hdeg ∅ (fun _ => ⟨0, hk⟩) (fun _ _ h => h.elim) r (by simp) hc'
    (by simpa using hr)

private lemma colorable_of_cherry {W : Type} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hk : 2 ≤ k) (hdeg : ∀ u : W, (H.neighborFinset u).card ≤ k)
    {r a b : W} (hra : H.Adj r a) (hrb : H.Adj r b) (hab_ne : a ≠ b) (hnab : ¬ H.Adj a b)
    (hconn : (H.induce ({a, b} : Set W)ᶜ).Connected) :
    H.Colorable k := by
  let f0 : W → Fin k := fun _ => ⟨0, by omega⟩
  have hf0 : ∀ x y : W, x ∈ ({a, b} : Set W) → y ∈ ({a, b} : Set W) → H.Adj x y → f0 x ≠ f0 y := by
    intro x y hx hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd hxy (H.loopless.irrefl _)
    · exact absurd hxy hnab
    · exact absurd hxy.symm hnab
    · exact absurd hxy (H.loopless.irrefl _)
  have hr : r ∉ ({a, b} : Set W) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hra.ne, hrb.ne⟩
  have hroot : ((H.neighborFinset r).filter (· ∈ ({a, b} : Set W)) |>.image f0).card +
               ((H.neighborFinset r).filter (· ∉ ({a, b} : Set W))).card < k := by
    have h1 : ((H.neighborFinset r).filter (· ∈ ({a, b} : Set W)) |>.image f0).card ≤ 1 := by
      have hsub : ((H.neighborFinset r).filter (· ∈ ({a, b} : Set W)) |>.image f0) ⊆ {⟨0, by omega⟩} := by
        intro c hc
        obtain ⟨_, _, rfl⟩ := mem_image.mp hc
        exact mem_singleton_self _
      exact (card_le_card hsub).trans (by simp)
    have h2 : 2 ≤ ((H.neighborFinset r).filter (· ∈ ({a, b} : Set W))).card := by
      have hsub : ({a, b} : Finset W) ⊆ (H.neighborFinset r).filter (· ∈ ({a, b} : Set W)) := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hra, by simp⟩
        · exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hrb, by simp⟩
      calc 2 = ({a, b} : Finset W).card := by rw [card_pair hab_ne]
        _ ≤ _ := card_le_card hsub
    have hsum := card_filter_add_card_filter_not (s := H.neighborFinset r) (p := fun w => w ∈ ({a, b} : Set W))
    have := hdeg r
    omega
  exact @colorable_of_precolor _ _ _ _ hdeg {a, b} f0 hf0 r hr hconn (by convert hroot)

-- Helper: glue two k-colorings agreeing on a single cut vertex w.
private lemma colorable_of_cut {W : Type} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hk : 0 < k) (hconn : H.Connected) (hdeg : ∀ u : W, (H.neighborFinset u).card ≤ k)
    {w : W} (hcut : ¬ (H.induce ({w} : Set W)ᶜ).Connected) :
    H.Colorable k := by
  let S : Set W := {w}ᶜ
  by_cases hneS : Nonempty S
  swap
  · refine ⟨⟨fun _ => ⟨0, hk⟩, fun {a b} hab => ?_⟩⟩
    have ha : a = w := by by_contra h; exact hneS ⟨⟨a, h⟩⟩
    have hb : b = w := by by_contra h; exact hneS ⟨⟨b, h⟩⟩
    exact absurd (ha.trans hb.symm ▸ hab) (H.loopless.irrefl _)
  obtain ⟨u0'⟩ := hneS
  have hu0 : u0'.val ≠ w := u0'.property
  let u0 : W := u0'.val
  have hnot_all : ∃ u1 : S, ¬ (H.induce S).Reachable u0' u1 := by
    by_contra h
    push Not at h
    exact hcut (@SimpleGraph.Connected.mk _ _ (fun a b => (h a).symm.trans (h b)) ⟨u0'⟩)
  obtain ⟨u1', hu1⟩ := hnot_all
  let A : Set W := {u | ∃ h : u ∈ S, (H.induce S).Reachable u0' ⟨u, h⟩}
  let B : Set W := {u | u ≠ w ∧ u ∉ A}
  have hno_edge : ∀ a b : W, a ∈ A → b ∈ B → ¬ H.Adj a b := by
    intro a b ⟨haS, haR⟩ ⟨hbne, hbA⟩ hab
    exact hbA ⟨hbne, haR.trans (SimpleGraph.Adj.reachable (show (H.induce S).Adj ⟨a, haS⟩ ⟨b, hbne⟩ from hab))⟩
  -- Show every vertex in A ∪ {w} reaches w inside A ∪ {w}, and w has a neighbor in B (so deg < k).
  have hA_conn : (H.induce (A ∪ {w})).Connected := by
    have hr_to_w : ∀ (a : W) (ha : a ∈ A ∪ {w}),
        (H.induce (A ∪ {w})).Reachable ⟨a, ha⟩ ⟨w, Or.inr rfl⟩ := by
      intro a ha
      rcases ha with haA | haw
      · obtain ⟨p⟩ := hconn a w
        have hex : ∀ {x y : W} (q : H.Walk x y) (hx : x ∈ A), y = w →
            (H.induce (A ∪ {w})).Reachable ⟨x, Or.inl hx⟩ ⟨w, Or.inr rfl⟩ := by
          intro x y q
          induction q with
          | nil => intro hx hy; subst hy; exfalso; exact hx.1 rfl
          | @cons x z y hxz q' ih =>
            intro hx hy
            by_cases hzw : z = w
            · exact SimpleGraph.Adj.reachable (show (H.induce (A ∪ {w})).Adj ⟨x, Or.inl hx⟩ ⟨w, Or.inr rfl⟩ from hzw ▸ hxz)
            · have hzA : z ∈ A := ⟨hzw, hx.2.trans (SimpleGraph.Adj.reachable (show (H.induce S).Adj ⟨x, hx.1⟩ ⟨z, hzw⟩ from hxz))⟩
              exact (SimpleGraph.Adj.reachable (show (H.induce (A ∪ {w})).Adj ⟨x, Or.inl hx⟩ ⟨z, Or.inl hzA⟩ from hxz)).trans (ih hzA hy)
        exact hex p haA rfl
      · rw [show (⟨a, Or.inr haw⟩ : (A ∪ {w} : Set W)) = ⟨w, Or.inr rfl⟩ from Subtype.ext haw]
    have : Nonempty (A ∪ {w} : Set W) := ⟨⟨w, Or.inr rfl⟩⟩
    exact SimpleGraph.Connected.mk (fun a b => (hr_to_w a.val a.property).trans (hr_to_w b.val b.property).symm)
  have hB_conn : (H.induce (B ∪ {w})).Connected := by
    have : Nonempty (B ∪ {w} : Set W) := ⟨⟨w, Or.inr rfl⟩⟩
    have hr_to_w : ∀ (b : W) (hb : b ∈ B ∪ {w}),
        (H.induce (B ∪ {w})).Reachable ⟨b, hb⟩ ⟨w, Or.inr rfl⟩ := by
      intro b hb
      rcases hb with hbB | hbw
      · obtain ⟨p⟩ := hconn b w
        have hex : ∀ {x y : W} (q : H.Walk x y) (hx : x ∈ B), y = w →
            (H.induce (B ∪ {w})).Reachable ⟨x, Or.inl hx⟩ ⟨w, Or.inr rfl⟩ := by
          intro x y q
          induction q with
          | nil => intro hx hy; subst hy; exact absurd rfl hx.1
          | @cons x z y hxz q' ih =>
            intro hx hy
            by_cases hzw : z = w
            · exact SimpleGraph.Adj.reachable (show (H.induce (B ∪ {w})).Adj ⟨x, Or.inl hx⟩ ⟨w, Or.inr rfl⟩ from hzw ▸ hxz)
            · have hzB : z ∈ B := ⟨hzw, fun hzA => hno_edge z x hzA hx hxz.symm⟩
              exact (SimpleGraph.Adj.reachable (show (H.induce (B ∪ {w})).Adj ⟨x, Or.inl hx⟩ ⟨z, Or.inl hzB⟩ from hxz)).trans (ih hzB hy)
        exact hex p hbB rfl
      · rw [show (⟨b, Or.inr hbw⟩ : (B ∪ {w} : Set W)) = ⟨w, Or.inr rfl⟩ from Subtype.ext hbw]
    have : Nonempty (B ∪ {w} : Set W) := ⟨⟨w, Or.inr rfl⟩⟩
    exact SimpleGraph.Connected.mk (fun a b => (hr_to_w a.val a.property).trans (hr_to_w b.val b.property).symm)
  -- w has a neighbor in A and a neighbor in B (from shortest walks from u0 and u1' to w).
  have hnbrA : ∃ a ∈ A, H.Adj w a := by
    obtain ⟨p⟩ := hconn u0 w
    have hex : ∀ {x y : W} (q : H.Walk x y), x ∈ A → y = w → ∃ a ∈ A, H.Adj w a := by
      intro x y q
      induction q with
      | nil => intro hx hy; subst hy; exact absurd rfl hx.1
      | @cons x z y hxz q' ih =>
        intro hx hy
        by_cases hzw : z = w
        · subst hzw; exact ⟨x, hx, hxz.symm⟩
        · exact ih ⟨hzw, hx.2.trans (SimpleGraph.Adj.reachable (show (H.induce S).Adj ⟨x, hx.1⟩ ⟨z, hzw⟩ from hxz))⟩ hy
    exact hex p ⟨hu0, SimpleGraph.Reachable.refl _⟩ rfl
  have hnbrB : ∃ b ∈ B, H.Adj w b := by
    obtain ⟨p⟩ := hconn u1'.val w
    have hu1B : u1'.val ∈ B := ⟨u1'.property, fun ⟨_, hr⟩ => hu1 hr⟩
    have hex : ∀ {x y : W} (q : H.Walk x y), x ∈ B → y = w → ∃ b ∈ B, H.Adj w b := by
      intro x y q
      induction q with
      | nil => intro hx hy; subst hy; exact absurd rfl hx.1
      | @cons x z y hxz q' ih =>
        intro hx hy
        by_cases hzw : z = w
        · subst hzw; exact ⟨x, hx, hxz.symm⟩
        · exact ih ⟨hzw, fun hzA => hno_edge z x hzA hx hxz.symm⟩ hy
    exact hex p hu1B rfl
  obtain ⟨a0, ha0A, hwa0⟩ := hnbrA
  obtain ⟨b0, hb0B, hwb0⟩ := hnbrB
  have hdeg_sub_le : ∀ (T : Set W) (u : T),
      ((H.induce T).neighborSet u).ncard ≤ (H.neighborSet u.val).ncard := fun T u => by
    have hsub : Subtype.val '' (H.induce T).neighborSet u ⊆ H.neighborSet u.val := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdeg_sub_lt : ∀ (T : Set W) (u : T) (z : W), H.Adj u.val z → z ∉ T →
      ((H.induce T).neighborSet u).ncard < (H.neighborSet u.val).ncard := fun T u z huz hzT => by
    have hsub : Subtype.val '' (H.induce T).neighborSet u ⊆ H.neighborSet u.val := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    have hnot : z ∉ Subtype.val '' (H.induce T).neighborSet u := by
      rintro ⟨x, _, rfl⟩; exact hzT x.property
    have hss : Subtype.val '' (H.induce T).neighborSet u ⊂ H.neighborSet u.val :=
      Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnot (heq ▸ huz)⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_lt_ncard hss (Set.toFinite _)
  have hcard_eq_ncard : ∀ {α : Type} [Fintype α] (F : SimpleGraph α) (u : α),
      (F.neighborFinset u).card = (F.neighborSet u).ncard := fun F u => by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  have hdegA_le : ∀ u : (A ∪ {w} : Set W), ((H.induce (A ∪ {w})).neighborFinset u).card ≤ k :=
    fun u => by
      have h1 : ((H.induce (A ∪ {w})).neighborFinset u).card = ((H.induce (A ∪ {w})).neighborSet u).ncard := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
      rw [h1]
      exact (hdeg_sub_le _ u).trans ((hcard_eq_ncard H u.val).symm ▸ hdeg u.val)
  have hdegB_le : ∀ u : (B ∪ {w} : Set W), ((H.induce (B ∪ {w})).neighborFinset u).card ≤ k :=
    fun u => by
      have h1 : ((H.induce (B ∪ {w})).neighborFinset u).card = ((H.induce (B ∪ {w})).neighborSet u).ncard := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
      rw [h1]
      exact (hdeg_sub_le _ u).trans ((hcard_eq_ncard H u.val).symm ▸ hdeg u.val)
  have hdegA_w : ((H.induce (A ∪ {w})).neighborFinset ⟨w, Or.inr rfl⟩).card < k := by
    have h1 : ((H.induce (A ∪ {w})).neighborFinset ⟨w, Or.inr rfl⟩).card =
        ((H.induce (A ∪ {w})).neighborSet ⟨w, Or.inr rfl⟩).ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
    rw [h1]
    exact (hdeg_sub_lt (A ∪ {w}) ⟨w, Or.inr rfl⟩ b0 hwb0 (fun h => by
      rcases h with hA | hxw
      · exact hb0B.2 hA
      · exact hb0B.1 hxw)).trans_le ((hcard_eq_ncard H w).symm ▸ hdeg w)
  have hdegB_w : ((H.induce (B ∪ {w})).neighborFinset ⟨w, Or.inr rfl⟩).card < k := by
    have h1 : ((H.induce (B ∪ {w})).neighborFinset ⟨w, Or.inr rfl⟩).card =
        ((H.induce (B ∪ {w})).neighborSet ⟨w, Or.inr rfl⟩).ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
    rw [h1]
    exact (hdeg_sub_lt (B ∪ {w}) ⟨w, Or.inr rfl⟩ a0 hwa0 (fun h => by
      rcases h with hB | hxw
      · exact hB.2 ha0A
      · exact ha0A.1 hxw)).trans_le ((hcard_eq_ncard H w).symm ▸ hdeg w)
  obtain ⟨fA⟩ := colorable_of_deg_lt hA_conn hdegA_le hdegA_w
  obtain ⟨fB⟩ := colorable_of_deg_lt hB_conn hdegB_le hdegB_w
  let sw : Equiv.Perm (Fin k) := Equiv.swap (fB ⟨w, Or.inr rfl⟩) (fA ⟨w, Or.inr rfl⟩)
  let col : W → Fin k := fun u =>
    if hu : u ∈ A ∪ {w} then fA ⟨u, hu⟩
    else sw (fB ⟨u, Or.inl ⟨fun heq => hu (Or.inr heq), fun hA => hu (Or.inl hA)⟩⟩)
  have col_mem : ∀ (u : W) (hu : u ∈ A ∪ {w}), col u = fA ⟨u, hu⟩ := fun u hu => by
    simp only [col, dif_pos hu]
  have col_not : ∀ (u : W) (hu : u ∉ A ∪ {w}),
      col u = sw (fB ⟨u, Or.inl ⟨fun heq => hu (Or.inr heq), fun hA => hu (Or.inl hA)⟩⟩) := fun u hu => by
    simp only [col, dif_neg hu]
  refine ⟨⟨col, ?_⟩⟩
  intro x y hxy
  by_cases hx : x ∈ A ∪ {w}
  · by_cases hy : y ∈ A ∪ {w}
    · rw [col_mem x hx, col_mem y hy]
      exact fA.valid (show (H.induce (A ∪ {w})).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
    · have hyB : y ∈ B := ⟨fun heq => hy (Or.inr heq), fun hA => hy (Or.inl hA)⟩
      rcases hx with hxA | hxw
      · exact absurd hxy (hno_edge x y hxA hyB)
      · rw [col_mem x (Or.inr hxw), col_not y hy]
        have hxeq : (⟨x, Or.inr hxw⟩ : (A ∪ {w} : Set W)) = ⟨w, Or.inr rfl⟩ := Subtype.ext hxw
        rw [hxeq, (Equiv.swap_apply_left (fB ⟨w, Or.inr rfl⟩) (fA ⟨w, Or.inr rfl⟩)).symm]
        intro heq
        exact fB.valid (show (H.induce (B ∪ {w})).Adj ⟨w, Or.inr rfl⟩ ⟨y, Or.inl hyB⟩ from hxw ▸ hxy) (sw.injective heq)
  · have hxB : x ∈ B := ⟨fun heq => hx (Or.inr heq), fun hA => hx (Or.inl hA)⟩
    by_cases hy : y ∈ A ∪ {w}
    · rcases hy with hyA | hyw
      · exact absurd hxy.symm (hno_edge y x hyA hxB)
      · rw [col_not x hx, col_mem y (Or.inr hyw)]
        have hyeq : (⟨y, Or.inr hyw⟩ : (A ∪ {w} : Set W)) = ⟨w, Or.inr rfl⟩ := Subtype.ext hyw
        rw [hyeq, (Equiv.swap_apply_left (fB ⟨w, Or.inr rfl⟩) (fA ⟨w, Or.inr rfl⟩)).symm]
        intro heq
        exact fB.valid (show (H.induce (B ∪ {w})).Adj ⟨x, Or.inl hxB⟩ ⟨w, Or.inr rfl⟩ from hyw ▸ hxy) (sw.injective heq)
    · rw [col_not x hx, col_not y hy]
      intro heq
      exact fB.valid (show (H.induce (B ∪ {w})).Adj ⟨x, Or.inl hxB⟩ ⟨y, Or.inl ⟨fun h => hy (Or.inr h), fun h => hy (Or.inl h)⟩⟩ from hxy) (sw.injective heq)

-- Brooks' theorem helper: every finite connected 2-connected graph with all degrees ≥ 3
-- that is not complete admits a cherry (r, a, b) with H - {a, b} connected.
private lemma exists_cherry_of_not_complete {W : Type} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected)
    (h2conn : ∀ w : W, (H.induce ({w} : Set W)ᶜ).Connected)
    (hdeg3 : ∀ u : W, 3 ≤ (H.neighborFinset u).card)
    (hnc : ∃ a b : W, a ≠ b ∧ ¬ H.Adj a b) :
    ∃ r a b : W, H.Adj r a ∧ H.Adj r b ∧ a ≠ b ∧ ¬ H.Adj a b ∧
      (H.induce ({a, b} : Set W)ᶜ).Connected := by
  -- Case 1: H is 3-connected (removing any pair leaves it connected).
  by_cases h3conn : ∀ a b : W, (H.induce ({a, b} : Set W)ᶜ).Connected
  · obtain ⟨u, v, huv, hnuv⟩ := hnc
    -- Pick a shortest path from u to v; its length is ≥ 2, so the first three vertices form a cherry!
    obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    have hge2 : 2 ≤ p.length := by
      rw [hp]
      have hpos : 0 < H.dist u v := hconn.pos_dist_of_ne huv
      by_contra hlt
      have heq1 : H.dist u v = 1 := by omega
      rw [← hp] at heq1
      cases p with
      | nil => simp at heq1
      | @cons _ w _ huw q =>
        cases q with
        | nil => exact hnuv huw
        | @cons _ _ _ _ _ => simp at heq1
    cases p with
    | nil => simp at hge2
    | @cons _ r _ hur q =>
      cases q with
      | nil => simp at hge2
      | @cons _ b _ hrb q' =>
        have hnab : ¬ H.Adj u b := by
          intro hub
          have h1 : H.dist u v ≤ 1 + q'.length := by
            have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hub q')
            simp only [SimpleGraph.Walk.length_cons] at this
            omega
          have h2 : H.dist u v = q'.length + 2 := by simpa using hp.symm
          omega
        have hub_ne : u ≠ b := by
          intro heq
          subst heq
          have h1 : H.dist u v ≤ q'.length := SimpleGraph.dist_le q'
          have h2 : H.dist u v = q'.length + 2 := by simpa using hp.symm
          omega
        exact ⟨r, u, b, hur.symm, hrb, hub_ne, hnab, h3conn u b⟩
  · -- Case 2: There exist r, x such that H - {r, x} is disconnected.
    push Not at h3conn
    obtain ⟨r, x0, hdisc0⟩ := h3conn
    have hrx0 : r ≠ x0 := by
      intro heq
      subst heq
      have he : ({r, r} : Set W)ᶜ = ({r} : Set W)ᶜ := by ext z; simp
      rw [he] at hdisc0
      exact hdisc0 (h2conn r)
    -- Define a "sep" pair (x, C) in H - r: x ≠ r, C is a nonempty proper connected component
    -- of H - {r, x} (as a Finset W disjoint from {r, x}, closed under adj in H - {r, x}).
    let isComp (x : W) (C : Finset W) : Prop :=
      x ≠ r ∧ C.Nonempty ∧ (∀ u ∈ C, u ≠ r ∧ u ≠ x) ∧
      (∀ u ∈ C, ∀ w : W, w ≠ r → w ≠ x → H.Adj u w → w ∈ C) ∧
      (∀ u ∈ C, ∀ w ∈ C, ∃ hw : ∀ z, z ∈ C → z ∈ ({r, x} : Set W)ᶜ,
        ∀ (hu : u ∈ ({r, x} : Set W)ᶜ) (hw' : w ∈ ({r, x} : Set W)ᶜ),
          (H.induce ({r, x} : Set W)ᶜ).Reachable ⟨u, hu⟩ ⟨w, hw'⟩)
    -- Simpler formulation: isComp x C means C is a nonempty closed proper subset of V \ {r, x}.
    let good (E : Finset W) (x : W) (C : Finset W) : Prop :=
      x ≠ r ∧ C.Nonempty ∧ C ⊆ E ∧
      (∀ u ∈ C, u ≠ r ∧ u ≠ x) ∧
      (∀ u ∈ C, ∀ w : W, w ≠ r → w ≠ x → H.Adj u w → w ∈ C) ∧
      (∃ u : W, u ≠ r ∧ u ≠ x ∧ u ∉ C)
    -- First helper: given any x ≠ r with H - {r, x} disconnected, extract a good (E, x, C)
    -- inside any side E that contains a vertex of H - {r, x} separated from x's other side.
    have exists_good_of_sep : ∀ (E : Finset W) (x : W), x ≠ r →
        (∃ u ∈ E, u ≠ r ∧ u ≠ x) →
        (∀ u ∈ E, ∀ w : W, w ≠ r → w ≠ x → H.Adj u w → w ∈ E) →
        (∃ v : W, v ≠ r ∧ v ≠ x ∧ v ∉ E) →
        ∃ C : Finset W, good E x C := by
      intro E x hxr ⟨u, huE, hur, hux⟩ hEcl ⟨v, hvr, hvx, hvE⟩
      let S : Set W := {r, x}ᶜ
      have huS : u ∈ S := by simp [S, hur, hux]
      let C : Finset W := Finset.univ.filter fun w => ∃ hw : w ∈ S, (H.induce S).Reachable ⟨u, huS⟩ ⟨w, hw⟩
      have hCE : C ⊆ E := by
        intro w hw
        obtain ⟨hwS, ⟨p⟩⟩ := (mem_filter.mp hw).2
        have walk_mem : ∀ {a b : S} (q : (H.induce S).Walk a b), a.val ∈ E → b.val ∈ E := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a b _ hab _ ih =>
            intro ha
            have hbS := b.property
            simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hbS
            exact ih (hEcl a.val ha b.val hbS.1 hbS.2 hab)
        exact walk_mem p huE
      refine ⟨C, hxr, ⟨u, mem_filter.mpr ⟨mem_univ _, huS, SimpleGraph.Reachable.refl _⟩⟩, hCE, ?_, ?_,
        ⟨v, hvr, hvx, fun hvC => hvE (hCE hvC)⟩⟩
      · intro w hw
        obtain ⟨hwS, _⟩ := (mem_filter.mp hw).2
        simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwS
        exact hwS
      · intro w hw z hzr hzx hwz
        obtain ⟨hwS, hwR⟩ := (mem_filter.mp hw).2
        have hzS : z ∈ S := by simp [S, hzr, hzx]
        exact mem_filter.mpr ⟨mem_univ _, hzS, hwR.trans (SimpleGraph.Adj.reachable (show (H.induce S).Adj ⟨w, hwS⟩ ⟨z, hzS⟩ from hwz))⟩
    -- Helper: given good E x C with C minimal in card over all (x', C') with x' ∈ E ∪ {x0'} and good E x' C'
    -- actually just pass a set X of allowed cut-vertices!
    have minimize_good : ∀ (E X : Finset W), (∃ x ∈ X, ∃ C, good E x C) →
        ∃ x ∈ X, ∃ C, good E x C ∧
          ∀ y ∈ X, ∀ D, good E y D → C.card ≤ D.card := by
      intro E X hex
      let P : ℕ → Prop := fun m => ∃ x ∈ X, ∃ C, good E x C ∧ C.card = m
      have hP : ∃ m, P m := by
        obtain ⟨x, hx, C, hg⟩ := hex
        exact ⟨C.card, x, hx, C, hg, rfl⟩
      obtain ⟨x, hx, C, hg, hc⟩ := Nat.find_spec hP
      refine ⟨x, hx, C, hg, fun y hy D hD => ?_⟩
      rw [hc]
      exact Nat.find_min' hP ⟨y, hy, D, hD, rfl⟩
    -- Helper: for any minimal (x, C) with C ⊆ X (and x ∈ X),
    -- (1) r has a neighbor a ∈ C, and
    -- (2) for any a ∈ C, every u ∈ C \ {a} reaches x in H - {r, a} staying in C ∪ {x}.
    have min_props : ∀ (E X : Finset W) (x : W) (C : Finset W),
        good E x C → C ⊆ X →
        (∀ y ∈ X, ∀ D, good E y D → C.card ≤ D.card) →
        (∃ a ∈ C, H.Adj r a) ∧
        (∀ a ∈ C, ∀ u (huC : u ∈ C) (hua : u ≠ a),
          (H.induce (({w | w ∈ C ∧ w ≠ a} ∪ {x}) : Set W)).Reachable
            ⟨u, Or.inl ⟨huC, hua⟩⟩ ⟨x, Or.inr rfl⟩) := by
      intro E X x C ⟨hxr, hCne, hCE, hCdisj, hCcl, ⟨vout, hvoutr, hvoutx, hvoutC⟩⟩ hCX hmin
      constructor
      · -- Claim 2: r has a neighbor in C (else x disconnects C from r in H).
        by_contra hno
        push Not at hno
        obtain ⟨u0, hu0C⟩ := hCne
        have hu0x : u0 ≠ x := (hCdisj u0 hu0C).2
        have hrx : r ≠ x := hxr.symm
        obtain ⟨p⟩ := (h2conn x).preconnected ⟨u0, hu0x⟩ ⟨r, hrx⟩
        let X : Set W := ({x} : Set W)ᶜ
        have stay : ∀ {p1 p2 : X} (q : (H.induce X).Walk p1 p2),
            p1.val ∈ C → p2.val ∈ C := by
          intro p1 p2 q
          induction q with
          | nil => exact id
          | @cons p1 p2 _ h12 _ ih =>
            intro h1
            have hp2r : p2.val ≠ r := fun heq => hno p1.val h1 (heq ▸ h12.symm)
            have hp2x : p2.val ≠ x := p2.property
            exact ih (hCcl p1.val h1 p2.val hp2r hp2x h12)
        have hrC : r ∈ C := stay p hu0C
        exact (hCdisj r hrC).1 rfl
      · -- Claim 1: for any a ∈ C, every u ∈ C \ {a} reaches x inside (C \ {a}) ∪ {x}.
        intro a haC u huC hua
        by_contra hnot
        let T : Set W := {w | w ∈ C ∧ w ≠ a} ∪ {x}
        let S : Set W := ({r, a} : Set W)ᶜ
        have haS : a ≠ r := (hCdisj a haC).1
        have huS : u ∈ S := by simp [S, (hCdisj u huC).1, hua]
        let D : Finset W := Finset.univ.filter fun w => ∃ hw : w ∈ S, (H.induce S).Reachable ⟨u, huS⟩ ⟨w, hw⟩
        have hDC : D ⊆ C := by
          intro w hw
          obtain ⟨hwS, ⟨p⟩⟩ := (mem_filter.mp hw).2
          have walk_T : ∀ {p1 p2 : S} (q : (H.induce S).Walk p1 p2)
              (h1 : p1.val ∈ C) (h1a : p1.val ≠ a),
              (H.induce T).Reachable ⟨p1.val, Or.inl ⟨h1, h1a⟩⟩ ⟨x, Or.inr rfl⟩ ∨
              (p2.val ∈ C ∧ p2.val ≠ a) := by
            intro p1 p2 q
            induction q with
            | nil => intro h1 h1a; exact Or.inr ⟨h1, h1a⟩
            | @cons p1 p2 _ h12 _ ih =>
              intro h1 h1a
              have hp2S := p2.property
              simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp2S
              by_cases hp2x : p2.val = x
              · left
                exact SimpleGraph.Adj.reachable (show (H.induce T).Adj ⟨p1.val, Or.inl ⟨h1, h1a⟩⟩ ⟨x, Or.inr rfl⟩ from hp2x ▸ h12)
              · have hp2C : p2.val ∈ C := hCcl p1.val h1 p2.val hp2S.1 hp2x h12
                have hstep : (H.induce T).Adj ⟨p1.val, Or.inl ⟨h1, h1a⟩⟩ ⟨p2.val, Or.inl ⟨hp2C, hp2S.2⟩⟩ := h12
                rcases ih hp2C hp2S.2 with hreach | hfinal
                · exact Or.inl ((SimpleGraph.Adj.reachable hstep).trans hreach)
                · exact Or.inr hfinal
          obtain ⟨p⟩ := (mem_filter.mp hw).2.2
          rcases walk_T p huC hua with hreach | ⟨hwC, _⟩
          · exact absurd hreach hnot
          · exact hwC
        have hxD : x ∉ D := by
          intro hxD
          obtain ⟨hxS, ⟨p⟩⟩ := (mem_filter.mp hxD).2
          have walk_T : ∀ {p1 p2 : S} (q : (H.induce S).Walk p1 p2)
              (h1 : p1.val ∈ C) (h1' : p1.val ≠ a), p2.val = x →
              (H.induce T).Reachable ⟨p1.val, Or.inl ⟨h1, h1'⟩⟩ ⟨x, Or.inr rfl⟩ := by
            intro p1 p2 q
            induction q with
            | nil => intro h1 _ h2; exact absurd (h2 ▸ h1) (fun h => (hCdisj x h).2 rfl)
            | @cons p1 p2 _ h12 _ ih =>
              intro h1 h1' h2
              have hp2S := p2.property
              simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp2S
              by_cases hp2x : p2.val = x
              · exact SimpleGraph.Adj.reachable (show (H.induce T).Adj ⟨p1.val, Or.inl ⟨h1, h1'⟩⟩ ⟨x, Or.inr rfl⟩ from hp2x ▸ h12)
              · have hp2C : p2.val ∈ C := hCcl p1.val h1 p2.val hp2S.1 hp2x h12
                exact (SimpleGraph.Adj.reachable (show (H.induce T).Adj ⟨p1.val, Or.inl ⟨h1, h1'⟩⟩ ⟨p2.val, Or.inl ⟨hp2C, hp2S.2⟩⟩ from h12)).trans (ih hp2C hp2S.2 h2)
          exact hnot (walk_T p huC hua rfl)
        have hDgood : good E a D := by
          refine ⟨haS, ⟨u, mem_filter.mpr ⟨mem_univ _, huS, SimpleGraph.Reachable.refl _⟩⟩, hDC.trans hCE, ?_, ?_,
            ⟨x, hxr, (hCdisj a haC).2.symm, hxD⟩⟩
          · intro w hw
            obtain ⟨hwS, _⟩ := (mem_filter.mp hw).2
            simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwS
            exact hwS
          · intro w hw z hzr hza hwz
            obtain ⟨hwS, hwR⟩ := (mem_filter.mp hw).2
            have hzS : z ∈ S := by simp [S, hzr, hza]
            exact mem_filter.mpr ⟨mem_univ _, hzS, hwR.trans (SimpleGraph.Adj.reachable (show (H.induce S).Adj ⟨w, hwS⟩ ⟨z, hzS⟩ from hwz))⟩
        have hss : D ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hDC, fun heq => by
          have haD : a ∈ D := heq ▸ haC
          exact ((mem_filter.mp haD).2.1) (by simp)⟩
        have hlt : D.card < C.card := card_lt_card hss
        exact absurd (hmin a (hCX haC) D hDgood) (not_le_of_gt hlt)
    -- Now extract two disjoint minimal components C and C'!
    let S0 : Set W := ({r, x0} : Set W)ᶜ
    have hnot_all0 : ∃ u0 v0 : S0, ¬ (H.induce S0).Reachable u0 v0 := by
      by_contra h
      push Not at h
      by_cases hne : Nonempty S0
      · have : Nonempty S0 := hne
        exact hdisc0 (SimpleGraph.Connected.mk h)
      · -- Impossible since deg(r) ≥ 3 so |V| ≥ 4!
        have : 3 ≤ (H.neighborFinset r).card := hdeg3 r
        have hcard : 4 ≤ Fintype.card W := by
          have hsub : insert r (H.neighborFinset r) ⊆ Finset.univ := subset_univ _
          have := card_le_card hsub
          rw [card_insert_of_notMem (H.notMem_neighborFinset_self r), card_univ] at this
          omega
        have hS0ne : ∃ z : W, z ≠ r ∧ z ≠ x0 := by
          by_contra hz
          push Not at hz
          have hsub : (Finset.univ : Finset W) ⊆ {r, x0} := by
            intro z _
            simp only [mem_insert, mem_singleton]
            by_cases hzr : z = r
            · exact Or.inl hzr
            · exact Or.inr (hz z hzr)
          have hle := (card_le_card hsub).trans (card_pair hrx0).le
          rw [card_univ] at hle
          omega
        obtain ⟨z, hzr, hzx0⟩ := hS0ne
        exact hne ⟨⟨z, by simp [S0, hzr, hzx0]⟩⟩
    obtain ⟨u0, v0, hnuv0⟩ := hnot_all0
    have hu0S := u0.property; have hv0S := v0.property
    simp only [S0, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu0S hv0S
    -- Cleanly build E_left := component of u0 in H - {r, x0}, E_right := (V \ {r, x0}) \ E_left.
    let E_left : Finset W := Finset.univ.filter fun w => ∃ hw : w ∈ S0, (H.induce S0).Reachable u0 ⟨w, hw⟩
    let E_right : Finset W := Finset.univ.filter fun w => w ≠ r ∧ w ≠ x0 ∧ w ∉ E_left
    have hE_left_cl : ∀ u ∈ E_left, ∀ w : W, w ≠ r → w ≠ x0 → H.Adj u w → w ∈ E_left := by
      intro u hu w hwr hwx huw
      obtain ⟨huS, huR⟩ := (mem_filter.mp hu).2
      have hwS : w ∈ S0 := by simp [S0, hwr, hwx]
      exact mem_filter.mpr ⟨mem_univ _, hwS, huR.trans (SimpleGraph.Adj.reachable (show (H.induce S0).Adj ⟨u, huS⟩ ⟨w, hwS⟩ from huw))⟩
    have hE_right_cl : ∀ u ∈ E_right, ∀ w : W, w ≠ r → w ≠ x0 → H.Adj u w → w ∈ E_right := by
      intro u hu w hwr hwx huw
      refine mem_filter.mpr ⟨mem_univ _, hwr, hwx, fun hwL => ?_⟩
      obtain ⟨hwS, hwR⟩ := (mem_filter.mp hwL).2
      have huS : u ∈ S0 := by
        have := (mem_filter.mp hu).2; simp [S0, this.1, this.2.1]
      exact (mem_filter.mp hu).2.2.2 (mem_filter.mpr ⟨mem_univ _, huS, hwR.trans (SimpleGraph.Adj.reachable (show (H.induce S0).Adj ⟨w, hwS⟩ ⟨u, huS⟩ from huw.symm))⟩)
    have hgood_L : good E_left x0 E_left :=
      ⟨hrx0.symm, ⟨u0.val, mem_filter.mpr ⟨mem_univ _, u0.property, SimpleGraph.Reachable.refl _⟩⟩,
       Subset.rfl, fun w hw => by
         have h := (mem_filter.mp hw).2.1
         simp only [S0, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
         exact h,
       hE_left_cl,
       ⟨v0.val, hv0S.1, hv0S.2, fun hvL => hnuv0 (mem_filter.mp hvL).2.2⟩⟩
    have hgood_R : good E_right x0 E_right :=
      ⟨hrx0.symm, ⟨v0.val, mem_filter.mpr ⟨mem_univ _, hv0S.1, hv0S.2, fun hvL => hnuv0 (mem_filter.mp hvL).2.2⟩⟩,
       Subset.rfl, fun w hw => ⟨(mem_filter.mp hw).2.1, (mem_filter.mp hw).2.2.1⟩,
       hE_right_cl,
       ⟨u0.val, hu0S.1, hu0S.2, fun huR => (mem_filter.mp huR).2.2.2 (mem_filter.mpr ⟨mem_univ _, u0.property, SimpleGraph.Reachable.refl _⟩)⟩⟩
    obtain ⟨x, hxX, C, hCgood, hCmin⟩ := minimize_good E_left (insert x0 E_left) ⟨x0, mem_insert_self _ _, E_left, hgood_L⟩
    obtain ⟨y, hyY, C', hC'good, hC'min⟩ := minimize_good E_right (insert x0 E_right) ⟨x0, mem_insert_self _ _, E_right, hgood_R⟩
    obtain ⟨⟨a, haC, hra⟩, hCpath⟩ := min_props E_left (insert x0 E_left) x C hCgood
      (fun w hw => mem_insert_of_mem (hCgood.2.2.1 hw)) hCmin
    obtain ⟨⟨b, hbC', hrb⟩, hC'path⟩ := min_props E_right (insert x0 E_right) y C' hC'good
      (fun w hw => mem_insert_of_mem (hC'good.2.2.1 hw)) hC'min
    have haL : a ∈ E_left := hCgood.2.2.1 haC
    have hbR : b ∈ E_right := hC'good.2.2.1 hbC'
    have hab_ne : a ≠ b := fun heq => (mem_filter.mp hbR).2.2.2 (heq ▸ haL)
    have hnab : ¬ H.Adj a b := fun hab => (mem_filter.mp hbR).2.2.2
      (hE_left_cl a haL b (mem_filter.mp hbR).2.1 (mem_filter.mp hbR).2.2.1 hab)
    -- Show H - {a, b} is connected by connecting every vertex to x0!
    let U : Set W := ({a, b} : Set W)ᶜ
    have hx0U : x0 ∈ U := by
      simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨(mem_filter.mp (by have := hCgood.2.2.2.1 a haC; exact mem_filter.mpr ⟨mem_univ _, this.1, (by
        have := (mem_filter.mp haL).2.1
        simp only [S0, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
        exact this.2)⟩ : a ∈ Finset.univ.filter fun w => w ≠ r ∧ w ≠ x0)).2.2.symm,
             (mem_filter.mp hbR).2.2.1.symm⟩
    have reach_x0 : ∀ u : U, (H.induce U).Reachable u ⟨x0, hx0U⟩ := by
      -- First helper: every w ∈ (V \ {r, a, b}) \ (C ∪ C') reaches x0 in H - {r, a, b}!
      have outside_reach : ∀ w : W, w ≠ r → w ≠ x0 → w ∉ C → w ∉ C' →
          ∀ (hwU : w ∈ U), (H.induce U).Reachable ⟨w, hwU⟩ ⟨x0, hx0U⟩ := by
        intro w hwr hwx0 hwC hwC' hwU
        obtain ⟨p⟩ := (h2conn r).preconnected ⟨w, hwr⟩ ⟨x0, hrx0.symm⟩
        -- Take a simple path! Wait: even simpler, prove directly by induction on p.toPath!
        let q := p.toPath
        let R : Set W := ({r} : Set W)ᶜ
        have avoid : ∀ {z1 z2 : R} (qp : (H.induce R).Walk z1 z2),
            qp.IsPath → z2.val = x0 → z1.val ∉ C → z1.val ∉ C' →
            ∀ (hz1U : z1.val ∈ U), (H.induce U).Reachable ⟨z1.val, hz1U⟩ ⟨x0, hx0U⟩ := by
          intro z1 z2 qp
          induction qp with
          | nil => intro _ hz2 _ _ hz1U; subst hz2; exact SimpleGraph.Reachable.refl _
          | @cons z1 z2 z3 h12 q' ih =>
            intro hpath hz3 hz1C hz1C' hz1U
            by_cases hz2x : z2.val = x0
            · exact SimpleGraph.Adj.reachable (show (H.induce U).Adj ⟨z1.val, hz1U⟩ ⟨x0, hx0U⟩ from hz2x ▸ h12)
            · by_cases hz2C : z2.val ∈ C
              · -- z1 ∉ C and z2 ∈ C with adj z1 z2 and z1 ≠ r => z1 = x!
                have hz1x : z1.val = x := by
                  by_contra hne
                  exact hz1C (hCgood.2.2.2.2.1 z2.val hz2C z1.val z1.property hne h12.symm)
                -- Since q' is a path ending at x0 ∉ C, q' must exit C at x = z1, contradicting IsPath!
                exfalso
                have hx0_notC : x0 ∉ C := fun h => by
                  have hL := hCgood.2.2.1 h
                  have hS := (mem_filter.mp hL).2.1
                  simp only [S0, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hS
                  exact hS.2 trivial
                have exit_C : ∀ {s t : R} (r' : (H.induce R).Walk s t),
                    s.val ∈ C → t.val ∉ C → x ∈ r'.support.map Subtype.val := by
                  intro s t r'
                  induction r' with
                  | nil => intro hs ht; exact absurd hs ht
                  | @cons s s' t hss' r'' ih' =>
                    intro hs ht
                    by_cases hs'C : s'.val ∈ C
                    · exact List.mem_cons_of_mem _ (ih' hs'C ht)
                    · have hs'x : s'.val = x := by
                        by_contra hne
                        exact hs'C (hCgood.2.2.2.2.1 s.val hs s'.val s'.property hne hss')
                      exact List.mem_cons_of_mem _ (by rw [← hs'x]; exact List.mem_map_of_mem r''.start_mem_support)
                have hmem := exit_C q' hz2C (hz3 ▸ hx0_notC)
                have hnodup := hpath.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
                obtain ⟨z, hz_sup, hz_eq⟩ := List.mem_map.mp hmem
                have : z = z1 := Subtype.ext (hz_eq.trans hz1x.symm)
                exact hnodup.1 (this ▸ hz_sup)
              · by_cases hz2C' : z2.val ∈ C'
                · have hz1y : z1.val = y := by
                    by_contra hne
                    exact hz1C' (hC'good.2.2.2.2.1 z2.val hz2C' z1.val z1.property hne h12.symm)
                  exfalso
                  have hx0_notC' : x0 ∉ C' := fun h => (mem_filter.mp (hC'good.2.2.1 h)).2.2.1 rfl
                  have exit_C' : ∀ {s t : R} (r' : (H.induce R).Walk s t),
                      s.val ∈ C' → t.val ∉ C' → y ∈ r'.support.map Subtype.val := by
                    intro s t r'
                    induction r' with
                    | nil => intro hs ht; exact absurd hs ht
                    | @cons s s' t hss' r'' ih' =>
                      intro hs ht
                      by_cases hs'C' : s'.val ∈ C'
                      · exact List.mem_cons_of_mem _ (ih' hs'C' ht)
                      · have hs'y : s'.val = y := by
                          by_contra hne
                          exact hs'C' (hC'good.2.2.2.2.1 s.val hs s'.val s'.property hne hss')
                        exact List.mem_cons_of_mem _ (by rw [← hs'y]; exact List.mem_map_of_mem r''.start_mem_support)
                  have hmem := exit_C' q' hz2C' (hz3 ▸ hx0_notC')
                  have hnodup := hpath.support_nodup
                  rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
                  obtain ⟨z, hz_sup, hz_eq⟩ := List.mem_map.mp hmem
                  have : z = z1 := Subtype.ext (hz_eq.trans hz1y.symm)
                  exact hnodup.1 (this ▸ hz_sup)
                · have hz2U : z2.val ∈ U := by
                    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                    exact ⟨fun h => hz2C (h ▸ haC), fun h => hz2C' (h ▸ hbC')⟩
                  have hstep : (H.induce U).Adj ⟨z1.val, hz1U⟩ ⟨z2.val, hz2U⟩ := h12
                  exact (SimpleGraph.Adj.reachable hstep).trans (ih hpath.of_cons hz3 hz2C hz2C' hz2U)
        exact avoid q.val q.property rfl hwC hwC' hwU
      have hliftC : ∀ {z1 z2 : ({w | w ∈ C ∧ w ≠ a} ∪ {x} : Set W)},
          (H.induce ({w | w ∈ C ∧ w ≠ a} ∪ {x} : Set W)).Reachable z1 z2 →
          ∀ (h1 : z1.val ∈ U) (h2 : z2.val ∈ U), (H.induce U).Reachable ⟨z1.val, h1⟩ ⟨z2.val, h2⟩ := by
        intro z1 z2 ⟨p⟩ h1 h2
        have hsub : ∀ w ∈ ({w | w ∈ C ∧ w ≠ a} ∪ {x} : Set W), w ∈ U := by
          intro w hw
          simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          rcases hw with ⟨hwC, hwa⟩ | rfl
          · exact ⟨hwa, fun hwb => (mem_filter.mp hbR).2.2.2 (hwb ▸ hCgood.2.2.1 hwC)⟩
          · exact ⟨(hCgood.2.2.2.1 a haC).2.symm, fun hxb => by
              rcases mem_insert.mp hxX with hx0eq | hxL
              · exact (mem_filter.mp hbR).2.2.1 (hxb.symm.trans hx0eq)
              · exact (mem_filter.mp hbR).2.2.2 (hxb ▸ hxL)⟩
        have lift : ∀ {s t : ({w | w ∈ C ∧ w ≠ a} ∪ {x} : Set W)}
            (q : (H.induce ({w | w ∈ C ∧ w ≠ a} ∪ {x} : Set W)).Walk s t),
            (H.induce U).Reachable ⟨s.val, hsub s.val s.property⟩ ⟨t.val, hsub t.val t.property⟩ := by
          intro s t q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons s s' t hss' _ ih =>
            exact (SimpleGraph.Adj.reachable (show (H.induce U).Adj ⟨s.val, hsub s.val s.property⟩ ⟨s'.val, hsub s'.val s'.property⟩ from hss')).trans ih
        exact lift p
      have hliftC' : ∀ {z1 z2 : ({w | w ∈ C' ∧ w ≠ b} ∪ {y} : Set W)},
          (H.induce ({w | w ∈ C' ∧ w ≠ b} ∪ {y} : Set W)).Reachable z1 z2 →
          ∀ (h1 : z1.val ∈ U) (h2 : z2.val ∈ U), (H.induce U).Reachable ⟨z1.val, h1⟩ ⟨z2.val, h2⟩ := by
        intro z1 z2 ⟨p⟩ h1 h2
        have hsub : ∀ w ∈ ({w | w ∈ C' ∧ w ≠ b} ∪ {y} : Set W), w ∈ U := by
          intro w hw
          simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          rcases hw with ⟨hwC', hwb⟩ | rfl
          · exact ⟨fun hwa => (mem_filter.mp (hC'good.2.2.1 hwC')).2.2.2 (hwa ▸ haL), hwb⟩
          · exact ⟨fun hya => by
              rcases mem_insert.mp hyY with hy0eq | hyR
              · have := (mem_filter.mp haL).2.1
                simp only [S0, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
                exact this.2 (hya.symm.trans hy0eq)
              · exact (mem_filter.mp hyR).2.2.2 (hya ▸ haL),
              (hC'good.2.2.2.1 b hbC').2.symm⟩
        have lift : ∀ {s t : ({w | w ∈ C' ∧ w ≠ b} ∪ {y} : Set W)}
            (q : (H.induce ({w | w ∈ C' ∧ w ≠ b} ∪ {y} : Set W)).Walk s t),
            (H.induce U).Reachable ⟨s.val, hsub s.val s.property⟩ ⟨t.val, hsub t.val t.property⟩ := by
          intro s t q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons s s' t hss' _ ih =>
            exact (SimpleGraph.Adj.reachable (show (H.induce U).Adj ⟨s.val, hsub s.val s.property⟩ ⟨s'.val, hsub s'.val s'.property⟩ from hss')).trans ih
        exact lift p
      intro u
      by_cases hur : u.val = r
      · -- Pick a third neighbor z of r distinct from a and b (since deg(r) ≥ 3).
        have hcard : 3 ≤ (H.neighborFinset r).card := hdeg3 r
        have hne_pair : ∃ z ∈ H.neighborFinset r, z ≠ a ∧ z ≠ b := by
          by_contra hz
          push Not at hz
          have hsub : H.neighborFinset r ⊆ {a, b} := by
            intro z hz'
            simp only [mem_insert, mem_singleton]
            by_cases hza : z = a
            · exact Or.inl hza
            · exact Or.inr (hz z hz' hza)
          have hle := (card_le_card hsub).trans (card_pair hab_ne).le
          omega
        obtain ⟨z, hzn, hza, hzb⟩ := hne_pair
        have hzU : z ∈ U := by
          simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hza, hzb⟩
        have hrz : (H.induce U).Adj u ⟨z, hzU⟩ := by
          change H.Adj u.val z; rw [hur]; exact (mem_neighborFinset _ _ _).mp hzn
        -- Apply the non-r case to z!
        have hzr : z ≠ r := ((mem_neighborFinset _ _ _).mp hzn).ne'
        refine (SimpleGraph.Adj.reachable hrz).trans ?_
        by_cases hzx0 : z = x0
        · subst hzx0; exact SimpleGraph.Reachable.refl _
        · by_cases hzC : z ∈ C
          · have hxU : x ∈ U := by
              simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨(hCgood.2.2.2.1 a haC).2.symm, fun hxb => by
                rcases mem_insert.mp hxX with hx0eq | hxL
                · exact (mem_filter.mp hbR).2.2.1 (hxb.symm.trans hx0eq)
                · exact (mem_filter.mp hbR).2.2.2 (hxb ▸ hxL)⟩
            have hz_to_x := hliftC (hCpath a haC z hzC hza) hzU hxU
            refine hz_to_x.trans ?_
            by_cases hxx0 : x = x0
            · subst hxx0; exact SimpleGraph.Reachable.refl _
            · exact outside_reach x hCgood.1 hxx0 (fun h => (hCgood.2.2.2.1 x h).2 rfl)
                (fun h => by
                  rcases mem_insert.mp hxX with hx0eq | hxL
                  · exact (mem_filter.mp (hC'good.2.2.1 h)).2.2.1 hx0eq
                  · exact (mem_filter.mp (hC'good.2.2.1 h)).2.2.2 hxL) hxU
          · by_cases hzC' : z ∈ C'
            · have hyU : y ∈ U := by
                simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨fun hya => by
                  rcases mem_insert.mp hyY with hy0eq | hyR
                  · have := (mem_filter.mp haL).2.1
                    simp only [S0, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
                    exact this.2 (hya.symm.trans hy0eq)
                  · exact (mem_filter.mp hyR).2.2.2 (hya ▸ haL),
                  (hC'good.2.2.2.1 b hbC').2.symm⟩
              have hz_to_y := hliftC' (hC'path b hbC' z hzC' hzb) hzU hyU
              refine hz_to_y.trans ?_
              by_cases hyx0 : y = x0
              · subst hyx0; exact SimpleGraph.Reachable.refl _
              · exact outside_reach y hC'good.1 hyx0
                  (fun h => by
                    rcases mem_insert.mp hyY with hy0eq | hyR
                    · have := (mem_filter.mp (hCgood.2.2.1 h)).2.1
                      simp only [S0, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
                      exact this.2 hy0eq
                    · exact (mem_filter.mp hyR).2.2.2 (hCgood.2.2.1 h))
                  (fun h => (hC'good.2.2.2.1 y h).2 rfl) hyU
            · exact outside_reach z hzr hzx0 hzC hzC' hzU
      · by_cases hux0 : u.val = x0
        · exact (show u = ⟨x0, hx0U⟩ from Subtype.ext hux0) ▸ SimpleGraph.Reachable.refl _
        · by_cases huC : u.val ∈ C
          · have hua : u.val ≠ a := fun h => u.property (by simp [h])
            have hxU : x ∈ U := by
              simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨(hCgood.2.2.2.1 a haC).2.symm, fun hxb => by
                rcases mem_insert.mp hxX with hx0eq | hxL
                · exact (mem_filter.mp hbR).2.2.1 (hxb.symm.trans hx0eq)
                · exact (mem_filter.mp hbR).2.2.2 (hxb ▸ hxL)⟩
            have hu_to_x := hliftC (hCpath a haC u.val huC hua) u.property hxU
            refine hu_to_x.trans ?_
            by_cases hxx0 : x = x0
            · subst hxx0; exact SimpleGraph.Reachable.refl _
            · exact outside_reach x hCgood.1 hxx0 (fun h => (hCgood.2.2.2.1 x h).2 rfl)
                (fun h => by
                  rcases mem_insert.mp hxX with hx0eq | hxL
                  · exact (mem_filter.mp (hC'good.2.2.1 h)).2.2.1 hx0eq
                  · exact (mem_filter.mp (hC'good.2.2.1 h)).2.2.2 hxL) hxU
          · by_cases huC' : u.val ∈ C'
            · have hub : u.val ≠ b := fun h => u.property (by simp [h])
              have hyU : y ∈ U := by
                simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨fun hya => by
                  rcases mem_insert.mp hyY with hy0eq | hyR
                  · have := (mem_filter.mp haL).2.1
                    simp only [S0, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
                    exact this.2 (hya.symm.trans hy0eq)
                  · exact (mem_filter.mp hyR).2.2.2 (hya ▸ haL),
                  (hC'good.2.2.2.1 b hbC').2.symm⟩
              have hu_to_y := hliftC' (hC'path b hbC' u.val huC' hub) u.property hyU
              refine hu_to_y.trans ?_
              by_cases hyx0 : y = x0
              · subst hyx0; exact SimpleGraph.Reachable.refl _
              · exact outside_reach y hC'good.1 hyx0
                  (fun h => by
                    rcases mem_insert.mp hyY with hy0eq | hyR
                    · have := (mem_filter.mp (hCgood.2.2.1 h)).2.1
                      simp only [S0, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
                      exact this.2 hy0eq
                    · exact (mem_filter.mp hyR).2.2.2 (hCgood.2.2.1 h))
                  (fun h => (hC'good.2.2.2.1 y h).2 rfl) hyU
            · exact outside_reach u.val hur hux0 huC huC' u.property
    have : Nonempty U := ⟨⟨x0, hx0U⟩⟩
    exact ⟨r, a, b, hra, hrb, hab_ne, hnab, SimpleGraph.Connected.mk (fun u v => (reach_x0 u).trans (reach_x0 v).symm)⟩

private lemma brooks_complete {W : Type} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hk : 3 ≤ k) (hconn : H.Connected)
    (hreg : ∀ u : W, (H.neighborFinset u).card = k)
    (hncol : ¬ H.Colorable k) :
    ∀ a b : W, a ≠ b → H.Adj a b := by
  by_contra hnc
  push Not at hnc
  have hdeg : ∀ u : W, (H.neighborFinset u).card ≤ k := fun u => (hreg u).le
  by_cases h2conn : ∀ w : W, (H.induce ({w} : Set W)ᶜ).Connected
  · obtain ⟨r, a, b, hra, hrb, hab_ne, hnab, hc⟩ :=
      exists_cherry_of_not_complete hconn h2conn (fun u => hk.trans_eq (hreg u).symm) hnc
    exact hncol (colorable_of_cherry (by omega) hdeg hra hrb hab_ne hnab hc)
  · push Not at h2conn
    obtain ⟨w, hcut⟩ := h2conn
    exact hncol (colorable_of_cut (by omega) hconn hdeg hcut)

end OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H3

open SimpleGraph Finset
open OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H3
open scoped Classical in
theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1.H3 := by
  intro V _ G k v c hk hpc hbij _
  let : Fintype V := Fintype.ofFinite V
  let C : Set V := {u | G.Reachable v u}
  let H : SimpleGraph C := G.induce C
  have hvC : v ∈ C := SimpleGraph.Reachable.refl v
  have hconn : H.Connected := by
    have to_v : ∀ u : C, H.Reachable ⟨v, hvC⟩ u := by
      intro u
      obtain ⟨p⟩ := u.property
      have lift : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ C),
          ∃ hb : b ∈ C, H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
        | @cons a b _ hab _ ih =>
          intro ha
          have hb : b ∈ C := ha.trans (SimpleGraph.Adj.reachable hab)
          obtain ⟨hb', hr⟩ := ih hb
          exact ⟨hb', (SimpleGraph.Adj.reachable (show H.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)).trans hr⟩
      exact (lift p hvC).2
    exact @SimpleGraph.Connected.mk _ _ (fun a b => (to_v a).symm.trans (to_v b)) ⟨⟨v, hvC⟩⟩
  have hreg : ∀ u : C, (H.neighborFinset u).card = k := by
    intro u
    obtain ⟨p⟩ := u.property
    obtain ⟨f, hf⟩ := exists_coloring_of_walk hbij p hpc
    have hnc := card_neighborSet_eq_of_bij (hbij u.val f hf)
    have heq : (H.neighborFinset u).image Subtype.val = G.neighborFinset u.val := by
      ext w
      simp only [mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨x, hux, rfl⟩; exact hux
      · intro huw
        exact ⟨⟨w, u.property.trans (SimpleGraph.Adj.reachable huw)⟩, huw, rfl⟩
    rw [← card_image_of_injective _ Subtype.val_injective, heq,
      ← Set.ncard_coe_finset]
    simpa [SimpleGraph.coe_neighborFinset] using hnc
  have hncol : ¬ H.Colorable k := by
    intro ⟨g⟩
    let f : V → Fin k := fun x => if hx : x ∈ C then g ⟨x, hx⟩ else c x
    have hf : ∀ a b, a ≠ v → b ≠ v → G.Adj a b → f a ≠ f b := by
      intro a b ha hb hab
      by_cases haC : a ∈ C
      · have hbC : b ∈ C := haC.trans (SimpleGraph.Adj.reachable hab)
        simp only [f, dif_pos haC, dif_pos hbC]
        exact g.valid (show H.Adj ⟨a, haC⟩ ⟨b, hbC⟩ from hab)
      · have hbC : b ∉ C := fun h => haC (h.trans (SimpleGraph.Adj.reachable hab.symm))
        simp only [f, dif_neg haC, dif_neg hbC]
        exact hpc a b ha hb hab
    obtain ⟨⟨w, hw⟩, hfw⟩ := (hbij v f hf).2 (g ⟨v, hvC⟩)
    have hwC : w ∈ C := SimpleGraph.Adj.reachable hw
    simp only [f, dif_pos hwC] at hfw
    exact g.valid (show H.Adj ⟨v, hvC⟩ ⟨w, hwC⟩ from hw) hfw.symm
  have hcomp := brooks_complete hk hconn hreg hncol
  intro x hx y hy hxy
  exact hcomp ⟨x, SimpleGraph.Adj.reachable hx⟩ ⟨y, SimpleGraph.Adj.reachable hy⟩
    (fun h => hxy (congrArg Subtype.val h))
