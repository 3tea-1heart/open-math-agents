import OMAStatements.S_arxiv_2303_10615

-- Reduction arxiv-2303.10615.R2 of Counting Circuit Double Covers
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Triangles and digons halve exactly: reduction to simple triangle-free cubic graphs

Contracting a triangle, or a digon together with a neighbouring vertex, gives a smaller loopless
connected bridgeless cubic multigraph with two vertices fewer, and every circuit double cover of the
smaller graph lifts to two different covers of the original one. So the bound `2 ^ (n / 2 - 1)`
passes from the smaller graph to the larger one, and strong induction leaves only simple
triangle-free graphs, split into 3-edge-colorable graphs (`H1`) and the others (`H2`).
The triangle step is Observation and Corollary material of the source paper (arXiv:2303.10615).
-/

namespace OMA.R_arxiv_2303_10615_R2
open OMA.S_arxiv_2303_10615

private lemma countP_split {α : Type} (C : Multiset α) (p q r : α → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ S ∈ C, (if p S then 1 else 0) = (if q S then 1 else 0) + (if r S then 1 else 0)) :
    C.countP p = C.countP q + C.countP r := by
  induction C using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih (fun S hS => h S (Multiset.mem_cons_of_mem hS))
    simp only [Multiset.countP_cons]
    omega

private lemma adj_symm {V E : Type} [DecidableEq V] (ends : E → Sym2 V) (S : Finset E) {e f : E}
    (h : Relation.ReflTransGen
      (fun e' f' => e' ∈ S ∧ f' ∈ S ∧ ∃ v : V, v ∈ ends e' ∧ v ∈ ends f') e f) :
    Relation.ReflTransGen
      (fun e' f' => e' ∈ S ∧ f' ∈ S ∧ ∃ v : V, v ∈ ends e' ∧ v ∈ ends f') f e := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨h1, h2, v, h3, h4⟩ := hbc
    exact Relation.ReflTransGen.head ⟨h2, h1, v, h4, h3⟩ ih

/-- Lifting a circuit through the contraction of `{u, v, w}`. -/
private lemma lift_circuit {V E V' E' : Type} [DecidableEq V] [DecidableEq E] [DecidableEq V']
    [DecidableEq E'] (ends : E → Sym2 V) (ends' : E' → Sym2 V') (i : E' → E) (π : V → V')
    (hi : Function.Injective i) (T : V → Prop) (R : E → Prop)
    (hends : ∀ e, ends' e = (ends (i e)).map π)
    (hπ : ∀ p q, π p = π q → p = q ∨ (T p ∧ T q))
    (hrange : ∀ e, (∃ e', i e' = e) ∨ R e)
    (hR : ∀ e, R e → ∀ t ∈ ends e, T t)
    (S' : Finset E') (S : Finset E) (hS : ∀ e', i e' ∈ S ↔ e' ∈ S')
    (hc : IsCircuit ends' S')
    (hdeg : ∀ t, T t → deg ends S t = 0 ∨ deg ends S t = 2)
    (hconn : ∀ e' f', e' ∈ S' → f' ∈ S' → (∃ t, T t ∧ t ∈ ends (i e')) →
      (∃ t, T t ∧ t ∈ ends (i f')) → Relation.ReflTransGen
      (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f) (i e') (i f'))
    (hconn2 : ∀ e ∈ S, R e → ∃ e' ∈ S', Relation.ReflTransGen
      (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f) e (i e')) :
    IsCircuit ends S := by
  obtain ⟨⟨e0, he0⟩, hd, hcon⟩ := hc
  refine ⟨⟨i e0, (hS e0).2 he0⟩, ?_, ?_⟩
  · intro t
    by_cases ht : T t
    · exact hdeg t ht
    · have : deg ends S t = deg ends' S' (π t) := by
        unfold deg
        have hf : S.filter (fun e => t ∈ ends e)
            = (S'.filter (fun e => π t ∈ ends' e)).map ⟨i, hi⟩ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨h1, h2⟩
            rcases hrange e with ⟨e', rfl⟩ | h
            · refine ⟨e', ⟨(hS e').1 h1, ?_⟩, rfl⟩
              rw [hends, Sym2.mem_map]
              exact ⟨t, h2, rfl⟩
            · exact absurd (hR e h t h2) ht
          · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
            refine ⟨(hS e').2 h1, ?_⟩
            rw [hends, Sym2.mem_map] at h2
            obtain ⟨s, hs, hst⟩ := h2
            rcases hπ s t hst with rfl | h
            · exact hs
            · exact absurd h.2 ht
        rw [hf, Finset.card_map]
      rw [this]
      exact hd _
  · have key : ∀ e' f', Relation.ReflTransGen
        (fun e f => e ∈ S' ∧ f ∈ S' ∧ ∃ v : V', v ∈ ends' e ∧ v ∈ ends' f) e' f' →
        Relation.ReflTransGen
        (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f) (i e') (i f') := by
      intro e' f' h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        refine ih.trans ?_
        obtain ⟨hb, hc', v, hv1, hv2⟩ := hbc
        rw [hends, Sym2.mem_map] at hv1 hv2
        obtain ⟨s, hs, hsv⟩ := hv1
        obtain ⟨r, hr, hrv⟩ := hv2
        rcases hπ s r (hsv.trans hrv.symm) with rfl | h
        · exact Relation.ReflTransGen.single ⟨(hS b).2 hb, (hS c).2 hc', s, hs, hr⟩
        · exact hconn b c hb hc' ⟨s, h.1, hs⟩ ⟨r, h.2, hr⟩
    have reach : ∀ e ∈ S, ∃ e' ∈ S', Relation.ReflTransGen
      (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f) e (i e') := by
      intro e he
      rcases hrange e with ⟨e', rfl⟩ | h
      · exact ⟨e', (hS e').1 he, Relation.ReflTransGen.refl⟩
      · exact hconn2 e he h
    intro e he f hf
    obtain ⟨e', he', h1⟩ := reach e he
    obtain ⟨f', hf', h2⟩ := reach f hf
    exact (h1.trans (key e' f' (hcon e' he' f' hf'))).trans (adj_symm ends S h2)

/-- Two families of lifts with the same restriction double the number of covers. -/
private lemma double_count {V E V' E' : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq V'] [DecidableEq E'] (ends : E → Sym2 V) (ends' : E' → Sym2 V') (i : E' → E)
    (hi : Function.Injective i)
    (hfin : {C : Multiset (Finset E) | IsCDC ends C}.Finite)
    (h : ∀ C', IsCDC ends' C' → ∃ D₁ D₂ : Multiset (Finset E), IsCDC ends D₁ ∧ IsCDC ends D₂ ∧
      D₁ ≠ D₂ ∧
      (D₁.map (fun S => S.preimage i hi.injOn)).filter (fun S => S ≠ ∅) = C' ∧
      (D₂.map (fun S => S.preimage i hi.injOn)).filter (fun S => S ≠ ∅) = C') :
    2 * nu ends' ≤ nu ends := by
  classical
  choose! F G hF hG hne hrF hrG using h
  set A : Set (Multiset (Finset E')) := {C | IsCDC ends' C} with hA
  have iF : Set.InjOn F A := fun a ha b hb hab => by rw [← hrF a ha, ← hrF b hb, hab]
  have iG : Set.InjOn G A := fun a ha b hb hab => by rw [← hrG a ha, ← hrG b hb, hab]
  have sub : F '' A ∪ G '' A ⊆ {C | IsCDC ends C} := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact hF a ha
    · exact hG a ha
  have dis : Disjoint (F '' A) (G '' A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have : a = b := by rw [← hrF a ha, ← hrG b hb, hab]
    subst this
    exact hne a ha hab.symm
  have fF : (F '' A).Finite := hfin.subset (Set.subset_union_left.trans sub)
  have fG : (G '' A).Finite := hfin.subset (Set.subset_union_right.trans sub)
  have := Set.ncard_le_ncard sub hfin
  rw [Set.ncard_union_eq dis fF fG, iF.ncard_image, iG.ncard_image] at this
  change 2 * A.ncard ≤ _
  unfold nu
  omega

private lemma deg_three {V E : Type} [DecidableEq V] [DecidableEq E] (ends : E → Sym2 V)
    (S : Finset E) (t : V) (p q r : E) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : ∀ e, t ∈ ends e ↔ e = p ∨ e = q ∨ e = r) :
    deg ends S t = (if p ∈ S then 1 else 0) + (if q ∈ S then 1 else 0) +
      (if r ∈ S then 1 else 0) := by
  unfold deg
  have : S.filter (fun e => t ∈ ends e) = ({p, q, r} : Finset E).filter (fun e => e ∈ S) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, h]
    tauto
  rw [this, Finset.card_filter, Finset.sum_insert (by simp [hpq, hpr]),
    Finset.sum_insert (by simp [hqr]), Finset.sum_singleton]
  omega

private lemma stp {V E : Type} [DecidableEq V] {ends : E → Sym2 V} {S : Finset E} {e f : E}
    (t : V) (he : e ∈ S) (hf : f ∈ S) (h1 : t ∈ ends e) (h2 : t ∈ ends f) :
    Relation.ReflTransGen
      (fun e' f' => e' ∈ S ∧ f' ∈ S ∧ ∃ v : V, v ∈ ends e' ∧ v ∈ ends f') e f :=
  Relation.ReflTransGen.single ⟨he, hf, t, h1, h2⟩

private lemma mkL {E E' : Type} [DecidableEq E] [DecidableEq E'] (i : E' → E)
    (hi : Function.Injective i) (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hia : ∀ e', i e' ≠ a) (hib : ∀ e', i e' ≠ b) (hic : ∀ e', i e' ≠ c)
    (Pa Pb Pc : Finset E' → Prop) :
    ∃ L : Finset E' → Finset E, ∀ S', (∀ e', i e' ∈ L S' ↔ e' ∈ S') ∧ (a ∈ L S' ↔ Pa S') ∧
      (b ∈ L S' ↔ Pb S') ∧ (c ∈ L S' ↔ Pc S') := by
  classical
  refine ⟨fun S' => S'.map ⟨i, hi⟩ ∪ ({a, b, c} : Finset E).filter
    (fun e => (e = a ∧ Pa S') ∨ (e = b ∧ Pb S') ∨ (e = c ∧ Pc S')), fun S' => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e'
    simp [hia, hib, hic, hi.eq_iff]
  · simp [hia, hab, hac]
  · simp [hib, hab.symm, hbc]
  · simp [hic, hac.symm, hbc.symm]

/-- Assemble lifted circuits and local circuits into a double cover. -/
private lemma cdc_lift {V E V' E' : Type} [DecidableEq V] [DecidableEq E] [DecidableEq V']
    [DecidableEq E'] (ends : E → Sym2 V) (ends' : E' → Sym2 V') (i : E' → E)
    (hi : Function.Injective i) (R : E → Prop)
    (hrange : ∀ e, (∃ e', i e' = e) ∨ R e)
    (C' : Multiset (Finset E')) (hC' : IsCDC ends' C') (L : Finset E' → Finset E)
    (hL : ∀ S' e', i e' ∈ L S' ↔ e' ∈ S') (hcirc : ∀ S' ∈ C', IsCircuit ends (L S'))
    (X : Multiset (Finset E)) (hX : ∀ S ∈ X, IsCircuit ends S) (hX2 : ∀ S ∈ X, ∀ e', i e' ∉ S)
    (hcnt : ∀ e, R e → C'.countP (fun S' => e ∈ L S') + X.countP (fun S => e ∈ S) = 2) :
    IsCDC ends (C'.map L + X) ∧
      ((C'.map L + X).map (fun S => S.preimage i hi.injOn)).filter (fun S => S ≠ ∅) = C' := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro S hS
    rcases Multiset.mem_add.1 hS with h | h
    · obtain ⟨S', h1, rfl⟩ := Multiset.mem_map.1 h
      exact hcirc S' h1
    · exact hX S h
  · intro e
    rw [← Multiset.countP_eq_card_filter, Multiset.countP_add, Multiset.countP_map,
      ← Multiset.countP_eq_card_filter]
    rcases hrange e with ⟨e', rfl⟩ | h
    · have h0 : X.countP (fun S => i e' ∈ S) = 0 :=
        Multiset.countP_eq_zero.2 (fun S hS => hX2 S hS e')
      rw [h0, add_zero]
      have := hC'.2 e'
      rw [← Multiset.countP_eq_card_filter] at this
      rw [← this]
      exact Multiset.countP_congr rfl (fun S' _ => by simp [hL])
    · exact hcnt e h
  · rw [Multiset.map_add, Multiset.filter_add, Multiset.map_map]
    have h1 : C'.map ((fun S => S.preimage i hi.injOn) ∘ L) = C' := by
      conv_rhs => rw [← Multiset.map_id C']
      refine Multiset.map_congr rfl (fun S' _ => ?_)
      ext e'
      simp [hL]
    have h2 : (X.map (fun S => S.preimage i hi.injOn)).filter (fun S => S ≠ ∅) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro S hS
      obtain ⟨S0, h3, rfl⟩ := Multiset.mem_map.1 hS
      simp only [ne_eq, not_not]
      ext e'
      simp [hX2 S0 h3 e']
    rw [h1, h2, add_zero, Multiset.filter_eq_self]
    intro S hS
    exact (hC'.1 S hS).1.ne_empty

/-- At a vertex with incident edges `x, y, z`, a circuit uses none or exactly two of them, and
in a double cover every pair is used by exactly one circuit. -/
private lemma pattern {V' E' : Type} [DecidableEq V'] [DecidableEq E'] (ends' : E' → Sym2 V')
    (C' : Multiset (Finset E')) (hC' : IsCDC ends' C') (o : V') (x y z : E')
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ho : ∀ e, o ∈ ends' e ↔ e = x ∨ e = y ∨ e = z) :
    (∀ S ∈ C', (x ∈ S ∧ y ∈ S ∧ z ∉ S) ∨ (x ∈ S ∧ y ∉ S ∧ z ∈ S) ∨ (x ∉ S ∧ y ∈ S ∧ z ∈ S) ∨
      (x ∉ S ∧ y ∉ S ∧ z ∉ S)) ∧
    C'.countP (fun S => x ∈ S ∧ y ∈ S) = 1 ∧ C'.countP (fun S => x ∈ S ∧ z ∈ S) = 1 ∧
    C'.countP (fun S => y ∈ S ∧ z ∈ S) = 1 := by
  have h1 : ∀ S ∈ C', (x ∈ S ∧ y ∈ S ∧ z ∉ S) ∨ (x ∈ S ∧ y ∉ S ∧ z ∈ S) ∨
      (x ∉ S ∧ y ∈ S ∧ z ∈ S) ∨ (x ∉ S ∧ y ∉ S ∧ z ∉ S) := by
    intro S hS
    have h := (hC'.1 S hS).2.1 o
    rw [deg_three ends' S o x y z hxy hxz hyz ho] at h
    by_cases a1 : x ∈ S <;> by_cases a2 : y ∈ S <;> by_cases a3 : z ∈ S <;>
      simp [a1, a2, a3] at h ⊢
  have cx := hC'.2 x
  have cy := hC'.2 y
  have cz := hC'.2 z
  rw [← Multiset.countP_eq_card_filter] at cx cy cz
  have ex := countP_split C' (fun S => x ∈ S) (fun S => x ∈ S ∧ y ∈ S) (fun S => x ∈ S ∧ z ∈ S)
    (by intro S hS; rcases h1 S hS with h | h | h | h <;> simp [h])
  have ey := countP_split C' (fun S => y ∈ S) (fun S => x ∈ S ∧ y ∈ S) (fun S => y ∈ S ∧ z ∈ S)
    (by intro S hS; rcases h1 S hS with h | h | h | h <;> simp [h])
  have ez := countP_split C' (fun S => z ∈ S) (fun S => x ∈ S ∧ z ∈ S) (fun S => y ∈ S ∧ z ∈ S)
    (by intro S hS; rcases h1 S hS with h | h | h | h <;> simp [h])
  refine ⟨h1, ?_, ?_, ?_⟩ <;> omega

private lemma circ3 {V E V' E' : Type} [DecidableEq V] [DecidableEq E] [DecidableEq V']
    [DecidableEq E'] (ends : E → Sym2 V) (ends' : E' → Sym2 V') (i : E' → E) (π : V → V')
    (hi : Function.Injective i) (u v w : V) (a b c : E) (x y z : E')
    (hends : ∀ e, ends' e = (ends (i e)).map π)
    (hπ : ∀ p q, π p = π q → p = q ∨ ((p = u ∨ p = v ∨ p = w) ∧ (q = u ∨ q = v ∨ q = w)))
    (hπv : π v = π u) (hπw : π w = π u)
    (hrange : ∀ e, (∃ e', i e' = e) ∨ (e = a ∨ e = b ∨ e = c))
    (hR : ∀ e, (e = a ∨ e = b ∨ e = c) → ∀ t ∈ ends e, t = u ∨ t = v ∨ t = w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hia : ∀ e', i e' ≠ a) (hib : ∀ e', i e' ≠ b) (hic : ∀ e', i e' ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hext : ∀ e' t, (t = u ∨ t = v ∨ t = w) → t ∈ ends (i e') → e' = x ∨ e' = y ∨ e' = z)
    (S' : Finset E') (S : Finset E) (hS : ∀ e', i e' ∈ S ↔ e' ∈ S') (hc : IsCircuit ends' S')
    (hdeg : ∀ t, (t = u ∨ t = v ∨ t = w) → deg ends S t = 0 ∨ deg ends S t = 2)
    (h12 : x ∈ S' → y ∈ S' → Relation.ReflTransGen
      (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f) (i x) (i y))
    (h13 : x ∈ S' → z ∈ S' → Relation.ReflTransGen
      (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f) (i x) (i z))
    (h23 : y ∈ S' → z ∈ S' → Relation.ReflTransGen
      (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f) (i y) (i z))
    (ha : a ∈ S → ∃ e' ∈ S', Relation.ReflTransGen
      (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f) a (i e'))
    (hb : b ∈ S → ∃ e' ∈ S', Relation.ReflTransGen
      (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f) b (i e'))
    (hc' : c ∈ S → ∃ e' ∈ S', Relation.ReflTransGen
      (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f) c (i e')) :
    IsCircuit ends S := by
  refine lift_circuit ends ends' i π hi (fun t => t = u ∨ t = v ∨ t = w)
    (fun e => e = a ∨ e = b ∨ e = c) hends hπ hrange hR S' S hS hc hdeg ?_ ?_
  · rintro e' f' he hf ⟨t, ht, hte⟩ ⟨s, hs, hsf⟩
    rcases hext e' t ht hte with rfl | rfl | rfl <;> rcases hext f' s hs hsf with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact h12 he hf
    · exact h13 he hf
    · exact adj_symm ends S (h12 hf he)
    · exact Relation.ReflTransGen.refl
    · exact h23 he hf
    · exact adj_symm ends S (h13 hf he)
    · exact adj_symm ends S (h23 hf he)
    · exact Relation.ReflTransGen.refl
  · rintro e he (rfl | rfl | rfl)
    · exact ha he
    · exact hb he
    · exact hc' he

private lemma tri_short {V E V' E' : Type} [DecidableEq V] [DecidableEq E] [DecidableEq V']
    [DecidableEq E'] (ends : E → Sym2 V) (ends' : E' → Sym2 V') (i : E' → E) (π : V → V')
    (hi : Function.Injective i) (u v w : V) (a b c : E) (x y z : E')
    (hends : ∀ e, ends' e = (ends (i e)).map π)
    (hπ : ∀ p q, π p = π q → p = q ∨ ((p = u ∨ p = v ∨ p = w) ∧ (q = u ∨ q = v ∨ q = w)))
    (hπv : π v = π u) (hπw : π w = π u)
    (hrange : ∀ e, (∃ e', i e' = e) ∨ (e = a ∨ e = b ∨ e = c))
    (hR : ∀ e, (e = a ∨ e = b ∨ e = c) → ∀ t ∈ ends e, t = u ∨ t = v ∨ t = w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hia : ∀ e', i e' ≠ a) (hib : ∀ e', i e' ≠ b) (hic : ∀ e', i e' ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hu : ∀ e, u ∈ ends e ↔ e = b ∨ e = c ∨ e = i x)
    (hv : ∀ e, v ∈ ends e ↔ e = a ∨ e = c ∨ e = i y)
    (hw : ∀ e, w ∈ ends e ↔ e = a ∨ e = b ∨ e = i z)
    (C' : Multiset (Finset E')) (hC' : IsCDC ends' C') :
    ∃ D : Multiset (Finset E), IsCDC ends D ∧ (D.map (fun S => S.preimage i hi.injOn)).filter (fun S => S ≠ ∅) = C' ∧ ({a, b, c} : Finset E) ∈ D := by
  have hext : ∀ e' t, (t = u ∨ t = v ∨ t = w) → t ∈ ends (i e') → e' = x ∨ e' = y ∨ e' = z := by
    intro e' t ht h
    have ia := hia e'
    have ib := hib e'
    have ic := hic e'
    have hh : i e' = i x ∨ i e' = i y ∨ i e' = i z := by
      rcases ht with rfl | rfl | rfl
      · have := (hu _).1 h
        tauto
      · have := (hv _).1 h
        tauto
      · have := (hw _).1 h
        tauto
    simpa only [hi.eq_iff] using hh
  have ho : ∀ e, π u ∈ ends' e ↔ e = x ∨ e = y ∨ e = z := by
    intro e
    rw [hends, Sym2.mem_map]
    constructor
    · rintro ⟨s, hs, hsu⟩
      rcases hπ s u hsu with rfl | h
      · exact hext e s (Or.inl rfl) hs
      · exact hext e s h.1 hs
    · rintro (rfl | rfl | rfl)
      · exact ⟨u, (hu _).2 (by simp), rfl⟩
      · exact ⟨v, (hv _).2 (by simp), hπv⟩
      · exact ⟨w, (hw _).2 (by simp), hπw⟩
  obtain ⟨pat, cxy, cxz, cyz⟩ := pattern ends' C' hC' (π u) x y z hxy hxz hyz ho
  obtain ⟨L, hL⟩ := mkL i hi a b c hab hac hbc hia hib hic (fun S => y ∈ S ∧ z ∈ S)
    (fun S => x ∈ S ∧ z ∈ S) (fun S => x ∈ S ∧ y ∈ S)
  have hcirc : ∀ S' ∈ C', IsCircuit ends (L S') := by
    intro S' hS'
    obtain ⟨m, ma, mb, mc⟩ := hL S'
    have mx := m x
    have my := m y
    have mz := m z
    rcases pat S' hS' with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;>
      simp [p1, p2, p3] at ma mb mc mx my mz <;>
      refine circ3 ends ends' i π hi u v w a b c x y z hends hπ hπv hπw hrange hR hab hac hbc hia hib hic hxy hxz hyz hext S' (L S') m (hC'.1 S' hS') ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u b c (i x) hbc (hib x).symm (hic x).symm hu]
        simp [mb, mc, mx]
      · rw [ht, deg_three ends _ v a c (i y) hac (hia y).symm (hic y).symm hv]
        simp [ma, mc, my]
      · rw [ht, deg_three ends _ w a b (i z) hab (hia z).symm (hib z).symm hw]
        simp [ma, mb, mz]
    · intro _ _
      exact ((stp u mx mc ((hu _).2 (by simp)) ((hu _).2 (by simp))).trans (stp v mc my ((hv _).2 (by simp)) ((hv _).2 (by simp))))
    · intro h1 h2
      exact absurd h2 p3
    · intro h1 h2
      exact absurd h2 p3
    · intro h
      exact absurd h (by assumption)
    · intro h
      exact absurd h (by assumption)
    · intro _
      exact ⟨x, p1, (stp u mc mx ((hu _).2 (by simp)) ((hu _).2 (by simp)))⟩
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u b c (i x) hbc (hib x).symm (hic x).symm hu]
        simp [mb, mc, mx]
      · rw [ht, deg_three ends _ v a c (i y) hac (hia y).symm (hic y).symm hv]
        simp [ma, mc, my]
      · rw [ht, deg_three ends _ w a b (i z) hab (hia z).symm (hib z).symm hw]
        simp [ma, mb, mz]
    · intro h1 h2
      exact absurd h2 p2
    · intro _ _
      exact ((stp u mx mb ((hu _).2 (by simp)) ((hu _).2 (by simp))).trans (stp w mb mz ((hw _).2 (by simp)) ((hw _).2 (by simp))))
    · intro h1 h2
      exact absurd h1 p2
    · intro h
      exact absurd h (by assumption)
    · intro _
      exact ⟨x, p1, (stp u mb mx ((hu _).2 (by simp)) ((hu _).2 (by simp)))⟩
    · intro h
      exact absurd h (by assumption)
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u b c (i x) hbc (hib x).symm (hic x).symm hu]
        simp [mb, mc, mx]
      · rw [ht, deg_three ends _ v a c (i y) hac (hia y).symm (hic y).symm hv]
        simp [ma, mc, my]
      · rw [ht, deg_three ends _ w a b (i z) hab (hia z).symm (hib z).symm hw]
        simp [ma, mb, mz]
    · intro h1 h2
      exact absurd h1 p1
    · intro h1 h2
      exact absurd h1 p1
    · intro _ _
      exact ((stp v my ma ((hv _).2 (by simp)) ((hv _).2 (by simp))).trans (stp w ma mz ((hw _).2 (by simp)) ((hw _).2 (by simp))))
    · intro _
      exact ⟨y, p2, (stp v ma my ((hv _).2 (by simp)) ((hv _).2 (by simp)))⟩
    · intro h
      exact absurd h (by assumption)
    · intro h
      exact absurd h (by assumption)
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u b c (i x) hbc (hib x).symm (hic x).symm hu]
        simp [mb, mc, mx]
      · rw [ht, deg_three ends _ v a c (i y) hac (hia y).symm (hic y).symm hv]
        simp [ma, mc, my]
      · rw [ht, deg_three ends _ w a b (i z) hab (hia z).symm (hib z).symm hw]
        simp [ma, mb, mz]
    · intro h1 h2
      exact absurd h1 p1
    · intro h1 h2
      exact absurd h1 p1
    · intro h1 h2
      exact absurd h1 p2
    · intro h
      exact absurd h (by assumption)
    · intro h
      exact absurd h (by assumption)
    · intro h
      exact absurd h (by assumption)

  have hT : IsCircuit ends ({a, b, c} : Finset E) := by
    refine ⟨⟨a, by simp⟩, ?_, ?_⟩
    · intro t
      by_cases ht : t = u ∨ t = v ∨ t = w
      · right
        rcases ht with ht | ht | ht
        · rw [ht, deg_three ends _ u b c (i x) hbc (hib x).symm (hic x).symm hu]
          simp [hab.symm, hac.symm, hbc, hbc.symm, hia, hib, hic]
        · rw [ht, deg_three ends _ v a c (i y) hac (hia y).symm (hic y).symm hv]
          simp [hab.symm, hac.symm, hbc, hbc.symm, hia, hib, hic]
        · rw [ht, deg_three ends _ w a b (i z) hab (hia z).symm (hib z).symm hw]
          simp [hab.symm, hac.symm, hbc, hbc.symm, hia, hib, hic]
      · left
        unfold deg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h
        exact ht (hR e (by simpa using he) t h)
    · have A : a ∈ ({a, b, c} : Finset E) := by simp
      have B : b ∈ ({a, b, c} : Finset E) := by simp
      have Cc : c ∈ ({a, b, c} : Finset E) := by simp
      have ab := stp (ends := ends) w A B ((hw _).2 (by simp)) ((hw _).2 (by simp))
      have ac := stp (ends := ends) v A Cc ((hv _).2 (by simp)) ((hv _).2 (by simp))
      have base : ∀ e ∈ ({a, b, c} : Finset E), Relation.ReflTransGen
          (fun e' f' => e' ∈ ({a, b, c} : Finset E) ∧ f' ∈ ({a, b, c} : Finset E) ∧
            ∃ v : V, v ∈ ends e' ∧ v ∈ ends f') a e := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact ab
        · exact ac
      intro e he f hf
      exact (adj_symm ends _ (base e he)).trans (base f hf)
  obtain ⟨h1, h2⟩ := cdc_lift ends ends' i hi (fun e => e = a ∨ e = b ∨ e = c) hrange C' hC' L
    (fun S' => (hL S').1) hcirc {{a, b, c}} (by simpa using hT)
    (by simp [hia, hib, hic]) (by
      rintro e (rfl | rfl | rfl)
      · simp only [(hL _).2.1, cyz]
        simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
      · simp only [(hL _).2.2.1, cxz]
        simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
      · simp only [(hL _).2.2.2, cxy]
        simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton])
  exact ⟨_, h1, h2, by simp⟩

private lemma tri_long {V E V' E' : Type} [DecidableEq V] [DecidableEq E] [DecidableEq V']
    [DecidableEq E'] (ends : E → Sym2 V) (ends' : E' → Sym2 V') (i : E' → E) (π : V → V')
    (hi : Function.Injective i) (u v w : V) (a b c : E) (x y z : E')
    (hends : ∀ e, ends' e = (ends (i e)).map π)
    (hπ : ∀ p q, π p = π q → p = q ∨ ((p = u ∨ p = v ∨ p = w) ∧ (q = u ∨ q = v ∨ q = w)))
    (hπv : π v = π u) (hπw : π w = π u)
    (hrange : ∀ e, (∃ e', i e' = e) ∨ (e = a ∨ e = b ∨ e = c))
    (hR : ∀ e, (e = a ∨ e = b ∨ e = c) → ∀ t ∈ ends e, t = u ∨ t = v ∨ t = w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hia : ∀ e', i e' ≠ a) (hib : ∀ e', i e' ≠ b) (hic : ∀ e', i e' ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hu : ∀ e, u ∈ ends e ↔ e = b ∨ e = c ∨ e = i x)
    (hv : ∀ e, v ∈ ends e ↔ e = a ∨ e = c ∨ e = i y)
    (hw : ∀ e, w ∈ ends e ↔ e = a ∨ e = b ∨ e = i z)
    (C' : Multiset (Finset E')) (hC' : IsCDC ends' C') :
    ∃ D : Multiset (Finset E), IsCDC ends D ∧ (D.map (fun S => S.preimage i hi.injOn)).filter (fun S => S ≠ ∅) = C' ∧ ({a, b, c} : Finset E) ∉ D := by
  have hext : ∀ e' t, (t = u ∨ t = v ∨ t = w) → t ∈ ends (i e') → e' = x ∨ e' = y ∨ e' = z := by
    intro e' t ht h
    have ia := hia e'
    have ib := hib e'
    have ic := hic e'
    have hh : i e' = i x ∨ i e' = i y ∨ i e' = i z := by
      rcases ht with rfl | rfl | rfl
      · have := (hu _).1 h
        tauto
      · have := (hv _).1 h
        tauto
      · have := (hw _).1 h
        tauto
    simpa only [hi.eq_iff] using hh
  have ho : ∀ e, π u ∈ ends' e ↔ e = x ∨ e = y ∨ e = z := by
    intro e
    rw [hends, Sym2.mem_map]
    constructor
    · rintro ⟨s, hs, hsu⟩
      rcases hπ s u hsu with rfl | h
      · exact hext e s (Or.inl rfl) hs
      · exact hext e s h.1 hs
    · rintro (rfl | rfl | rfl)
      · exact ⟨u, (hu _).2 (by simp), rfl⟩
      · exact ⟨v, (hv _).2 (by simp), hπv⟩
      · exact ⟨w, (hw _).2 (by simp), hπw⟩
  obtain ⟨pat, cxy, cxz, cyz⟩ := pattern ends' C' hC' (π u) x y z hxy hxz hyz ho
  obtain ⟨L, hL⟩ := mkL i hi a b c hab hac hbc hia hib hic
    (fun S => (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S)) (fun S => (x ∈ S ∧ y ∈ S) ∨ (y ∈ S ∧ z ∈ S))
    (fun S => (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S))
  have hcirc : ∀ S' ∈ C', IsCircuit ends (L S') := by
    intro S' hS'
    obtain ⟨m, ma, mb, mc⟩ := hL S'
    have mx := m x
    have my := m y
    have mz := m z
    rcases pat S' hS' with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;>
      simp [p1, p2, p3] at ma mb mc mx my mz <;>
      refine circ3 ends ends' i π hi u v w a b c x y z hends hπ hπv hπw hrange hR hab hac hbc hia hib hic hxy hxz hyz hext S' (L S') m (hC'.1 S' hS') ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u b c (i x) hbc (hib x).symm (hic x).symm hu]
        simp [mb, mc, mx]
      · rw [ht, deg_three ends _ v a c (i y) hac (hia y).symm (hic y).symm hv]
        simp [ma, mc, my]
      · rw [ht, deg_three ends _ w a b (i z) hab (hia z).symm (hib z).symm hw]
        simp [ma, mb, mz]
    · intro _ _
      exact (((stp u mx mb ((hu _).2 (by simp)) ((hu _).2 (by simp))).trans (stp w mb ma ((hw _).2 (by simp)) ((hw _).2 (by simp)))).trans (stp v ma my ((hv _).2 (by simp)) ((hv _).2 (by simp))))
    · intro h1 h2
      exact absurd h2 p3
    · intro h1 h2
      exact absurd h2 p3
    · intro _
      exact ⟨y, p2, (stp v ma my ((hv _).2 (by simp)) ((hv _).2 (by simp)))⟩
    · intro _
      exact ⟨x, p1, (stp u mb mx ((hu _).2 (by simp)) ((hu _).2 (by simp)))⟩
    · intro h
      exact absurd h (by assumption)
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u b c (i x) hbc (hib x).symm (hic x).symm hu]
        simp [mb, mc, mx]
      · rw [ht, deg_three ends _ v a c (i y) hac (hia y).symm (hic y).symm hv]
        simp [ma, mc, my]
      · rw [ht, deg_three ends _ w a b (i z) hab (hia z).symm (hib z).symm hw]
        simp [ma, mb, mz]
    · intro h1 h2
      exact absurd h2 p2
    · intro _ _
      exact (((stp u mx mc ((hu _).2 (by simp)) ((hu _).2 (by simp))).trans (stp v mc ma ((hv _).2 (by simp)) ((hv _).2 (by simp)))).trans (stp w ma mz ((hw _).2 (by simp)) ((hw _).2 (by simp))))
    · intro h1 h2
      exact absurd h1 p2
    · intro _
      exact ⟨z, p3, (stp w ma mz ((hw _).2 (by simp)) ((hw _).2 (by simp)))⟩
    · intro h
      exact absurd h (by assumption)
    · intro _
      exact ⟨x, p1, (stp u mc mx ((hu _).2 (by simp)) ((hu _).2 (by simp)))⟩
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u b c (i x) hbc (hib x).symm (hic x).symm hu]
        simp [mb, mc, mx]
      · rw [ht, deg_three ends _ v a c (i y) hac (hia y).symm (hic y).symm hv]
        simp [ma, mc, my]
      · rw [ht, deg_three ends _ w a b (i z) hab (hia z).symm (hib z).symm hw]
        simp [ma, mb, mz]
    · intro h1 h2
      exact absurd h1 p1
    · intro h1 h2
      exact absurd h1 p1
    · intro _ _
      exact (((stp v my mc ((hv _).2 (by simp)) ((hv _).2 (by simp))).trans (stp u mc mb ((hu _).2 (by simp)) ((hu _).2 (by simp)))).trans (stp w mb mz ((hw _).2 (by simp)) ((hw _).2 (by simp))))
    · intro h
      exact absurd h (by assumption)
    · intro _
      exact ⟨z, p3, (stp w mb mz ((hw _).2 (by simp)) ((hw _).2 (by simp)))⟩
    · intro _
      exact ⟨y, p2, (stp v mc my ((hv _).2 (by simp)) ((hv _).2 (by simp)))⟩
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u b c (i x) hbc (hib x).symm (hic x).symm hu]
        simp [mb, mc, mx]
      · rw [ht, deg_three ends _ v a c (i y) hac (hia y).symm (hic y).symm hv]
        simp [ma, mc, my]
      · rw [ht, deg_three ends _ w a b (i z) hab (hia z).symm (hib z).symm hw]
        simp [ma, mb, mz]
    · intro h1 h2
      exact absurd h1 p1
    · intro h1 h2
      exact absurd h1 p1
    · intro h1 h2
      exact absurd h1 p2
    · intro h
      exact absurd h (by assumption)
    · intro h
      exact absurd h (by assumption)
    · intro h
      exact absurd h (by assumption)

  have ca := countP_split C' (fun S => (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S))
    (fun S => x ∈ S ∧ y ∈ S) (fun S => x ∈ S ∧ z ∈ S)
    (by intro S hS; rcases pat S hS with h | h | h | h <;> simp [h])
  have cb := countP_split C' (fun S => (x ∈ S ∧ y ∈ S) ∨ (y ∈ S ∧ z ∈ S))
    (fun S => x ∈ S ∧ y ∈ S) (fun S => y ∈ S ∧ z ∈ S)
    (by intro S hS; rcases pat S hS with h | h | h | h <;> simp [h])
  have cc := countP_split C' (fun S => (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S))
    (fun S => x ∈ S ∧ z ∈ S) (fun S => y ∈ S ∧ z ∈ S)
    (by intro S hS; rcases pat S hS with h | h | h | h <;> simp [h])
  rw [cxy, cxz] at ca
  rw [cxy, cyz] at cb
  rw [cxz, cyz] at cc
  obtain ⟨h1, h2⟩ := cdc_lift ends ends' i hi (fun e => e = a ∨ e = b ∨ e = c) hrange C' hC' L
    (fun S' => (hL S').1) hcirc 0 (by simp) (by simp) (by
      rintro e (rfl | rfl | rfl)
      · simp only [(hL _).2.1, ca, Multiset.countP_zero]
      · simp only [(hL _).2.2.1, cb, Multiset.countP_zero]
      · simp only [(hL _).2.2.2, cc, Multiset.countP_zero])
  refine ⟨_, h1, h2, ?_⟩
  rw [add_zero, Multiset.mem_map]
  rintro ⟨S', hS', h⟩
  obtain ⟨e', he'⟩ := (hC'.1 S' hS').1
  have := ((hL S').1 e').2 he'
  rw [h] at this
  simp [hia, hib, hic] at this

private lemma dig_lift {V E V' E' : Type} [DecidableEq V] [DecidableEq E] [DecidableEq V']
    [DecidableEq E'] (ends : E → Sym2 V) (ends' : E' → Sym2 V') (i : E' → E) (π : V → V')
    (hi : Function.Injective i) (u v w : V) (a b c : E) (x y z : E')
    (hends : ∀ e, ends' e = (ends (i e)).map π)
    (hπ : ∀ p q, π p = π q → p = q ∨ ((p = u ∨ p = v ∨ p = w) ∧ (q = u ∨ q = v ∨ q = w)))
    (hπv : π v = π u) (hπw : π w = π u)
    (hrange : ∀ e, (∃ e', i e' = e) ∨ (e = a ∨ e = b ∨ e = c))
    (hR : ∀ e, (e = a ∨ e = b ∨ e = c) → ∀ t ∈ ends e, t = u ∨ t = v ∨ t = w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hia : ∀ e', i e' ≠ a) (hib : ∀ e', i e' ≠ b) (hic : ∀ e', i e' ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hu : ∀ e, u ∈ ends e ↔ e = a ∨ e = b ∨ e = i x)
    (hv : ∀ e, v ∈ ends e ↔ e = a ∨ e = b ∨ e = c)
    (hw : ∀ e, w ∈ ends e ↔ e = c ∨ e = i y ∨ e = i z)
    (C' : Multiset (Finset E')) (hC' : IsCDC ends' C') :
    ∃ D : Multiset (Finset E), IsCDC ends D ∧ (D.map (fun S => S.preimage i hi.injOn)).filter (fun S => S ≠ ∅) = C' ∧
      D.countP (fun S => a ∈ S ∧ i y ∈ S) = 1 ∧ D.countP (fun S => b ∈ S ∧ i y ∈ S) = 0 := by
  have hext : ∀ e' t, (t = u ∨ t = v ∨ t = w) → t ∈ ends (i e') → e' = x ∨ e' = y ∨ e' = z := by
    intro e' t ht h
    have ia := hia e'
    have ib := hib e'
    have ic := hic e'
    have hh : i e' = i x ∨ i e' = i y ∨ i e' = i z := by
      rcases ht with rfl | rfl | rfl
      · have := (hu _).1 h
        tauto
      · have := (hv _).1 h
        tauto
      · have := (hw _).1 h
        tauto
    simpa only [hi.eq_iff] using hh
  have ho : ∀ e, π u ∈ ends' e ↔ e = x ∨ e = y ∨ e = z := by
    intro e
    rw [hends, Sym2.mem_map]
    constructor
    · rintro ⟨s, hs, hsu⟩
      rcases hπ s u hsu with rfl | h
      · exact hext e s (Or.inl rfl) hs
      · exact hext e s h.1 hs
    · rintro (rfl | rfl | rfl)
      · exact ⟨u, (hu _).2 (by simp), rfl⟩
      · exact ⟨w, (hw _).2 (by simp), hπw⟩
      · exact ⟨w, (hw _).2 (by simp), hπw⟩
  obtain ⟨pat, cxy, cxz, cyz⟩ := pattern ends' C' hC' (π u) x y z hxy hxz hyz ho
  obtain ⟨L, hL⟩ := mkL i hi a b c hab hac hbc hia hib hic
    (fun S => x ∈ S ∧ y ∈ S) (fun S => x ∈ S ∧ z ∈ S) (fun S => x ∈ S)
  have hcirc : ∀ S' ∈ C', IsCircuit ends (L S') := by
    intro S' hS'
    obtain ⟨m, ma, mb, mc⟩ := hL S'
    have mx := m x
    have my := m y
    have mz := m z
    rcases pat S' hS' with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;>
      simp [p1, p2, p3] at ma mb mc mx my mz <;>
      refine circ3 ends ends' i π hi u v w a b c x y z hends hπ hπv hπw hrange hR hab hac hbc hia hib hic hxy hxz hyz hext S' (L S') m (hC'.1 S' hS') ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u a b (i x) hab (hia x).symm (hib x).symm hu]
        simp [ma, mb, mx]
      · rw [ht, deg_three ends _ v a b c hab hac hbc hv]
        simp [ma, mb, mc]
      · rw [ht, deg_three ends _ w c (i y) (i z) (hic y).symm (hic z).symm (fun h => hyz (hi h)) hw]
        simp [mc, my, mz]
    · intro _ _
      exact (((stp u mx ma ((hu _).2 (by simp)) ((hu _).2 (by simp))).trans (stp v ma mc ((hv _).2 (by simp)) ((hv _).2 (by simp)))).trans (stp w mc my ((hw _).2 (by simp)) ((hw _).2 (by simp))))
    · intro h1 h2
      exact absurd h2 p3
    · intro h1 h2
      exact absurd h2 p3
    · intro _
      exact ⟨x, p1, (stp u ma mx ((hu _).2 (by simp)) ((hu _).2 (by simp)))⟩
    · intro h
      exact absurd h (by assumption)
    · intro _
      exact ⟨y, p2, (stp w mc my ((hw _).2 (by simp)) ((hw _).2 (by simp)))⟩
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u a b (i x) hab (hia x).symm (hib x).symm hu]
        simp [ma, mb, mx]
      · rw [ht, deg_three ends _ v a b c hab hac hbc hv]
        simp [ma, mb, mc]
      · rw [ht, deg_three ends _ w c (i y) (i z) (hic y).symm (hic z).symm (fun h => hyz (hi h)) hw]
        simp [mc, my, mz]
    · intro h1 h2
      exact absurd h2 p2
    · intro _ _
      exact (((stp u mx mb ((hu _).2 (by simp)) ((hu _).2 (by simp))).trans (stp v mb mc ((hv _).2 (by simp)) ((hv _).2 (by simp)))).trans (stp w mc mz ((hw _).2 (by simp)) ((hw _).2 (by simp))))
    · intro h1 h2
      exact absurd h1 p2
    · intro h
      exact absurd h (by assumption)
    · intro _
      exact ⟨x, p1, (stp u mb mx ((hu _).2 (by simp)) ((hu _).2 (by simp)))⟩
    · intro _
      exact ⟨z, p3, (stp w mc mz ((hw _).2 (by simp)) ((hw _).2 (by simp)))⟩
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u a b (i x) hab (hia x).symm (hib x).symm hu]
        simp [ma, mb, mx]
      · rw [ht, deg_three ends _ v a b c hab hac hbc hv]
        simp [ma, mb, mc]
      · rw [ht, deg_three ends _ w c (i y) (i z) (hic y).symm (hic z).symm (fun h => hyz (hi h)) hw]
        simp [mc, my, mz]
    · intro h1 h2
      exact absurd h1 p1
    · intro h1 h2
      exact absurd h1 p1
    · intro _ _
      exact (stp w my mz ((hw _).2 (by simp)) ((hw _).2 (by simp)))
    · intro h
      exact absurd h (by assumption)
    · intro h
      exact absurd h (by assumption)
    · intro h
      exact absurd h (by assumption)
    · rintro t (ht | ht | ht)
      · rw [ht, deg_three ends _ u a b (i x) hab (hia x).symm (hib x).symm hu]
        simp [ma, mb, mx]
      · rw [ht, deg_three ends _ v a b c hab hac hbc hv]
        simp [ma, mb, mc]
      · rw [ht, deg_three ends _ w c (i y) (i z) (hic y).symm (hic z).symm (fun h => hyz (hi h)) hw]
        simp [mc, my, mz]
    · intro h1 h2
      exact absurd h1 p1
    · intro h1 h2
      exact absurd h1 p1
    · intro h1 h2
      exact absurd h1 p2
    · intro h
      exact absurd h (by assumption)
    · intro h
      exact absurd h (by assumption)
    · intro h
      exact absurd h (by assumption)

  have hT : IsCircuit ends ({a, b} : Finset E) := by
    refine ⟨⟨a, by simp⟩, ?_, ?_⟩
    · intro t
      by_cases ht : t = u ∨ t = v ∨ t = w
      · rcases ht with ht | ht | ht
        · right
          rw [ht, deg_three ends _ u a b (i x) hab (hia x).symm (hib x).symm hu]
          simp [hia, hib]
        · right
          rw [ht, deg_three ends _ v a b c hab hac hbc hv]
          simp [hac.symm, hbc.symm]
        · left
          rw [ht, deg_three ends _ w c (i y) (i z) (hic y).symm (hic z).symm (fun h => hyz (hi h)) hw]
          simp [hac.symm, hbc.symm, hia, hib]
      · left
        unfold deg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        exact ht (hR e (by tauto) t h)
    · have A : a ∈ ({a, b} : Finset E) := by simp
      have B : b ∈ ({a, b} : Finset E) := by simp
      have ab := stp (ends := ends) u A B ((hu _).2 (by simp)) ((hu _).2 (by simp))
      intro e he f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact ab
      · exact adj_symm ends _ ab
      · exact Relation.ReflTransGen.refl
  have cx := hC'.2 x
  rw [← Multiset.countP_eq_card_filter] at cx
  obtain ⟨h1, h2⟩ := cdc_lift ends ends' i hi (fun e => e = a ∨ e = b ∨ e = c) hrange C' hC' L
    (fun S' => (hL S').1) hcirc {{a, b}} (by simpa using hT)
    (by simp [hia, hib]) (by
      rintro e (rfl | rfl | rfl)
      · simp only [(hL _).2.1, cxy]
        simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
      · simp only [(hL _).2.2.1, cxz]
        simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
      · simp only [(hL _).2.2.2, cx]
        simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, hac.symm, hbc.symm])
  refine ⟨_, h1, h2, ?_, ?_⟩
  · rw [Multiset.countP_add, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    have e1 : C'.countP (fun S => a ∈ L S ∧ i y ∈ L S) = C'.countP (fun S => x ∈ S ∧ y ∈ S) :=
      Multiset.countP_congr rfl (fun S _ => by simp only [(hL S).2.1, (hL S).1]; simp)
    rw [e1, cxy]
    simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, hia, hib]
  · rw [Multiset.countP_add, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    have e1 : C'.countP (fun S => b ∈ L S ∧ i y ∈ L S) = 0 := by
      rw [Multiset.countP_eq_zero]
      intro S hS
      simp only [(hL S).2.2.1, (hL S).1]
      rcases pat S hS with h | h | h | h <;> simp [h]
    rw [e1]
    simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, hia, hib]

/-- Contracting a connected triple `u, v, w` with three internal edges `a, b, c` and three external
edges keeps all hypotheses and removes two vertices. -/
private lemma contract {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : Loopless ends) (hcub : Cubic ends)
    (hconn : ConnectedWithout ends ∅) (hbridge : ∀ e : E, ConnectedWithout ends {e})
    (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (a b c x y z : E)
    (hR : ∀ e, (e = a ∨ e = b ∨ e = c) → ∀ t ∈ ends e, t = u ∨ t = v ∨ t = w)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ c) (hy : y ≠ a ∧ y ≠ b ∧ y ≠ c) (hz : z ≠ a ∧ z ≠ b ∧ z ≠ c)
    (hext : ∀ e, ¬ (e = a ∨ e = b ∨ e = c) →
      ((u ∈ ends e ∨ v ∈ ends e ∨ w ∈ ends e) ↔ e = x ∨ e = y ∨ e = z))
    (hone : ∀ e, ¬ (e = a ∨ e = b ∨ e = c) → ∀ s t, ends e = s(s, t) →
      ¬ ((s = u ∨ s = v ∨ s = w) ∧ (t = u ∨ t = v ∨ t = w))) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq V') (_ : DecidableEq E')
      (ends' : E' → Sym2 V') (i : E' → E) (π : V → V') (x' y' z' : E'),
      Function.Injective i ∧ i x' = x ∧ i y' = y ∧ i z' = z ∧
      (∀ e, ends' e = (ends (i e)).map π) ∧
      (∀ p q, π p = π q → p = q ∨ ((p = u ∨ p = v ∨ p = w) ∧ (q = u ∨ q = v ∨ q = w))) ∧
      π v = π u ∧ π w = π u ∧
      (∀ e, (∃ e', i e' = e) ∨ (e = a ∨ e = b ∨ e = c)) ∧
      (∀ e', ¬ (i e' = a ∨ i e' = b ∨ i e' = c)) ∧
      Fintype.card V' + 2 = Fintype.card V ∧
      Loopless ends' ∧ Cubic ends' ∧ ConnectedWithout ends' ∅ ∧
      (∀ e : E', ConnectedWithout ends' {e}) := by
  classical
  let V' := {t : V // t ≠ v ∧ t ≠ w}
  let E' := {e : E // ¬ (e = a ∨ e = b ∨ e = c)}
  let π : V → V' := fun t => if h : t ≠ v ∧ t ≠ w then ⟨t, h⟩ else ⟨u, huv, huw⟩
  let i : E' → E := Subtype.val
  let ends' : E' → Sym2 V' := fun e => (ends (i e)).map π
  have hi : Function.Injective i := Subtype.val_injective
  have πval : ∀ t : V, (t ≠ v ∧ t ≠ w) → (π t).1 = t := by
    intro t h
    simp [π, h]
  have πT : ∀ t : V, ¬ (t ≠ v ∧ t ≠ w) → π t = ⟨u, huv, huw⟩ := by
    intro t h
    simp only [π, dif_neg h]
  have πu : π u = ⟨u, huv, huw⟩ := Subtype.ext (πval u ⟨huv, huw⟩)
  have πv : π v = π u := by rw [πu, πT v (by simp)]
  have πw : π w = π u := by rw [πu, πT w (by simp)]
  have hπ : ∀ p q, π p = π q →
      p = q ∨ ((p = u ∨ p = v ∨ p = w) ∧ (q = u ∨ q = v ∨ q = w)) := by
    intro p q h
    have h' := congrArg Subtype.val h
    by_cases hp : p ≠ v ∧ p ≠ w <;> by_cases hq : q ≠ v ∧ q ≠ w
    · rw [πval p hp, πval q hq] at h'
      exact Or.inl h'
    · rw [πval p hp, πT q hq] at h'
      right
      exact ⟨Or.inl h', by tauto⟩
    · rw [πT p hp, πval q hq] at h'
      right
      exact ⟨by tauto, Or.inl h'.symm⟩
    · right
      exact ⟨by tauto, by tauto⟩
  have hπT : ∀ p, (p = u ∨ p = v ∨ p = w) → π p = π u := by
    rintro p (rfl | rfl | rfl)
    · rfl
    · exact πv
    · exact πw
  have hout : ∀ t : V', t ≠ π u → ¬ (t.1 = u ∨ t.1 = v ∨ t.1 = w) := by
    intro t ht h
    apply ht
    rw [πu]
    rcases h with h | h | h
    · exact Subtype.ext h
    · exact absurd h t.2.1
    · exact absurd h t.2.2
  have hpath : ∀ (D : Set E) (D' : Set E'), (∀ e' : E', e' ∈ D' → i e' ∈ D) →
      ConnectedWithout ends D → ConnectedWithout ends' D' := by
    intro D D' hD h p q
    have key : ∀ s t : V, Relation.ReflTransGen (fun x y => ∃ e : E, e ∉ D ∧ ends e = s(x, y)) s t →
        Relation.ReflTransGen (fun x y => ∃ e : E', e ∉ D' ∧ ends' e = s(x, y)) (π s) (π t) := by
      intro s t hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | @tail m n _ hmn ih =>
        obtain ⟨e, he, hee⟩ := hmn
        by_cases hr : e = a ∨ e = b ∨ e = c
        · have h1 := hπT m (hR e hr m (by rw [hee]; simp))
          have h2 := hπT n (hR e hr n (by rw [hee]; simp))
          rw [h2, ← h1]
          exact ih
        · refine ih.tail ⟨⟨e, hr⟩, fun h => he (hD _ h), ?_⟩
          change (ends e).map π = _
          rw [hee, Sym2.map_mk]
    have := key p.1 q.1 (h p.1 q.1)
    rwa [show π p.1 = p from Subtype.ext (πval _ p.2),
      show π q.1 = q from Subtype.ext (πval _ q.2)] at this
  refine ⟨V', E', inferInstance, inferInstance, inferInstance, inferInstance, ends', i, π,
    ⟨x, by tauto⟩, ⟨y, by tauto⟩, ⟨z, by tauto⟩, hi, rfl, rfl, rfl, fun e => rfl, hπ, πv, πw,
    ?_, fun e' => e'.2, ?_, ?_, ?_, hpath ∅ ∅ (by simp) hconn, fun e => hpath {i e} {e} ?_ (hbridge _)⟩
  · intro e
    by_cases h : e = a ∨ e = b ∨ e = c
    · exact Or.inr h
    · exact Or.inl ⟨⟨e, h⟩, rfl⟩
  · have h1 : Fintype.card V' = (Finset.univ.filter (fun t : V => t ≠ v ∧ t ≠ w)).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun t : V => t ≠ v ∧ t ≠ w) = (Finset.univ.erase v).erase w := by
      ext t
      simp [and_comm]
    have h3 : 2 ≤ Fintype.card V := by
      have := Finset.card_le_univ ({v, w} : Finset V)
      rwa [Finset.card_pair hvw] at this
    rw [h1, h2, Finset.card_erase_of_mem (by simp [hvw.symm]), Finset.card_erase_of_mem (by simp),
      Finset.card_univ]
    omega
  · intro e hd
    have hl := hloop (i e)
    have ho := hone (i e) e.2
    change ((ends (i e)).map π).IsDiag at hd
    induction hE : ends (i e) using Sym2.ind with
    | _ s t =>
      rw [hE] at hl hd
      rw [Sym2.map_mk] at hd
      have hd' : π s = π t := by simpa using hd
      rcases hπ s t hd' with h | h
      · exact hl (by simpa using h)
      · exact ho s t hE h
  · intro t
    by_cases ht : t = π u
    · subst ht
      have := deg_three ends' Finset.univ (π u) (⟨x, by tauto⟩ : E') ⟨y, by tauto⟩ ⟨z, by tauto⟩
        (fun h => hxy (congrArg Subtype.val h)) (fun h => hxz (congrArg Subtype.val h))
        (fun h => hyz (congrArg Subtype.val h)) ?_
      · rw [this]
        simp
      · intro e
        have h1 : π u ∈ ends' e ↔ (u ∈ ends (i e) ∨ v ∈ ends (i e) ∨ w ∈ ends (i e)) := by
          change π u ∈ (ends (i e)).map π ↔ _
          rw [Sym2.mem_map]
          constructor
          · rintro ⟨s, hs, hsu⟩
            rcases hπ s u hsu with rfl | h
            · exact Or.inl hs
            · rcases h.1 with rfl | rfl | rfl
              · exact Or.inl hs
              · exact Or.inr (Or.inl hs)
              · exact Or.inr (Or.inr hs)
          · rintro (h | h | h)
            · exact ⟨u, h, rfl⟩
            · exact ⟨v, h, πv⟩
            · exact ⟨w, h, πw⟩
        rw [h1, hext _ e.2]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Or.inl (Subtype.ext h))
          · exact Or.inr (Or.inr (Subtype.ext h))
        · rintro (h | h | h)
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (Or.inl (congrArg Subtype.val h))
          · exact Or.inr (Or.inr (congrArg Subtype.val h))
    · have hT := hout t ht
      have h3 := hcub t.1
      rw [← h3]
      unfold deg
      have hf : (Finset.univ : Finset E).filter (fun e => t.1 ∈ ends e)
          = ((Finset.univ : Finset E').filter (fun e => t ∈ ends' e)).map ⟨i, hi⟩ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        have hm : ∀ e' : E', t ∈ ends' e' ↔ t.1 ∈ ends (i e') := by
          intro e'
          change t ∈ (ends (i e')).map π ↔ _
          rw [Sym2.mem_map]
          constructor
          · rintro ⟨s, hs, hst⟩
            have : π s = π t.1 := by rw [hst]; exact (Subtype.ext (πval _ t.2)).symm
            rcases hπ s t.1 this with h | h
            · exact h ▸ hs
            · exact absurd h.2 hT
          · intro h
            exact ⟨t.1, h, Subtype.ext (πval _ t.2)⟩
        constructor
        · intro h
          have hr : ¬ (e = a ∨ e = b ∨ e = c) := fun hr => hT (hR e hr _ h)
          exact ⟨⟨e, hr⟩, (hm _).2 h, rfl⟩
        · rintro ⟨e', h1, rfl⟩
          exact (hm e').1 h1
      rw [hf, Finset.card_map]
  · intro e' h
    rw [Set.mem_singleton_iff] at h ⊢
    rw [h]

private lemma isCDC_finite {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) : {C : Multiset (Finset E) | IsCDC ends C}.Finite := by
  let U : Multiset (Finset E) := (Finset.univ : Finset (Finset E)).val +
    (Finset.univ : Finset (Finset E)).val
  refine (U.powerset.toFinset.finite_toSet).subset ?_
  intro C hC
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
  intro S
  by_cases hS : S ∈ C
  · obtain ⟨e, he⟩ := (hC.1 S hS).1
    have hcnt : C.count S ≤ (C.filter fun T => e ∈ T).card := by
      have h1 : C.count S ≤ (C.filter fun T => e ∈ T).count S := by
        rw [Multiset.count_filter]; simp [he]
      exact h1.trans (Multiset.count_le_card _ _)
    have h2 : (C.filter fun T => e ∈ T).card = 2 := hC.2 e
    have hU1 : (Finset.univ : Finset (Finset E)).val.count S = 1 :=
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ S)
    have hU : U.count S = 2 := by
      simp [U, Multiset.count_add, hU1]
    omega
  · simp [Multiset.count_eq_zero.mpr hS]

/-- At a cubic vertex, two known incident edges determine a third one. -/
private lemma third {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (hcub : Cubic ends) (t : V) (p q : E) (hpq : p ≠ q)
    (hp : t ∈ ends p) (hq : t ∈ ends q) :
    ∃ r, r ≠ p ∧ r ≠ q ∧ ∀ e, t ∈ ends e ↔ e = p ∨ e = q ∨ e = r := by
  have h := hcub t
  unfold deg at h
  set F := (Finset.univ : Finset E).filter (fun e => t ∈ ends e) with hF
  have hsub : ({p, q} : Finset E) ⊆ F := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [hF, hp, hq]
  have hc : (F \ {p, q}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hpq, h]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 hc
  have hr' : r ∈ F \ {p, q} := by rw [hr]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
  refine ⟨r, hr'.2.1, hr'.2.2, fun e => ?_⟩
  have h1 : t ∈ ends e ↔ e ∈ F := by simp [hF]
  rw [h1]
  constructor
  · intro he
    by_cases h2 : e = p
    · exact Or.inl h2
    by_cases h3 : e = q
    · exact Or.inr (Or.inl h3)
    have : e ∈ F \ {p, q} := by simp [he, h2, h3]
    rw [hr] at this
    exact Or.inr (Or.inr (by simpa using this))
  · rintro (rfl | rfl | rfl)
    · exact hsub (by simp)
    · exact hsub (by simp)
    · exact hr'.1

/-- A set of vertices closed under the edges outside `D` contains everything. -/
private lemma closed_all {V E : Type} (ends : E → Sym2 V) (D : Set E)
    (h : ConnectedWithout ends D) (P : V → Prop) (s : V) (hs : P s)
    (hP : ∀ e, e ∉ D → ∀ p q, ends e = s(p, q) → P p → P q) (t : V) : P t := by
  have := h s t
  induction this with
  | refl => exact hs
  | tail _ hbc ih =>
    obtain ⟨e, he, hee⟩ := hbc
    exact hP e he _ _ hee ih

private lemma ext_tri {E : Type} {a b c x y z e : E} (h : ¬ (e = a ∨ e = b ∨ e = c)) :
    ((e = b ∨ e = c ∨ e = x) ∨ (e = a ∨ e = c ∨ e = y) ∨ (e = a ∨ e = b ∨ e = z)) ↔
      e = x ∨ e = y ∨ e = z := by
  tauto

private lemma ext_dig {E : Type} {a b c x y z e : E} (h : ¬ (e = a ∨ e = b ∨ e = c)) :
    ((e = a ∨ e = b ∨ e = x) ∨ (e = a ∨ e = b ∨ e = c) ∨ (e = c ∨ e = y ∨ e = z)) ↔
      e = x ∨ e = y ∨ e = z := by
  tauto

private lemma two_of_three {V : Type} (P : V → Prop) (u v w s t : V)
    (hs : s = u ∨ s = v ∨ s = w) (ht : t = u ∨ t = v ∨ t = w) (hne : s ≠ t)
    (h1 : ¬ (P u ∧ P v)) (h2 : ¬ (P u ∧ P w)) (h3 : ¬ (P v ∧ P w)) (ps : P s) (pt : P t) :
    False := by
  rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;> rw [hs] at ps hne <;>
    rw [ht] at pt hne
  · exact hne rfl
  · exact h1 ⟨ps, pt⟩
  · exact h2 ⟨ps, pt⟩
  · exact h1 ⟨pt, ps⟩
  · exact hne rfl
  · exact h3 ⟨ps, pt⟩
  · exact h2 ⟨pt, ps⟩
  · exact h3 ⟨pt, ps⟩
  · exact hne rfl

set_option maxHeartbeats 1600000 in
/-- A triangle whose vertices span no digon doubles the number of covers. -/
private lemma triangle_step {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : Loopless ends) (hcub : Cubic ends)
    (hconn : ConnectedWithout ends ∅) (hbridge : ∀ e : E, ConnectedWithout ends {e})
    (hsimple : Function.Injective ends)
    (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (a b c : E)
    (ha : ends a = s(v, w)) (hb : ends b = s(u, w)) (hc : ends c = s(u, v)) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq V') (_ : DecidableEq E')
      (ends' : E' → Sym2 V'), Fintype.card V' + 2 = Fintype.card V ∧
      Loopless ends' ∧ Cubic ends' ∧ ConnectedWithout ends' ∅ ∧
      (∀ e : E', ConnectedWithout ends' {e}) ∧ 2 * nu ends' ≤ nu ends := by
  have hab : a ≠ b := by
    intro h
    have h' : u ∈ ends a := by rw [h, hb]; simp
    rw [ha, Sym2.mem_iff] at h'
    exact h'.elim huv huw
  have hac : a ≠ c := by
    intro h
    have h' : u ∈ ends a := by rw [h, hc]; simp
    rw [ha, Sym2.mem_iff] at h'
    exact h'.elim huv huw
  have hbc : b ≠ c := by
    intro h
    have h' : v ∈ ends b := by rw [h, hc]; simp
    rw [hb, Sym2.mem_iff] at h'
    exact h'.elim huv.symm hvw
  obtain ⟨x, hxb, hxc, hu⟩ := third ends hcub u b c hbc (by simp [hb]) (by simp [hc])
  obtain ⟨y, hya, hyc, hv⟩ := third ends hcub v a c hac (by simp [ha]) (by simp [hc])
  obtain ⟨z, hza, hzb, hw⟩ := third ends hcub w a b hab (by simp [ha]) (by simp [hb])
  have hua : u ∉ ends a := by simp [ha, huv, huw]
  have hvb : v ∉ ends b := by simp [hb, huv.symm, hvw]
  have hwc : w ∉ ends c := by simp [hc, huw.symm, hvw.symm]
  have hxa : x ≠ a := fun h => hua (h ▸ (hu x).2 (by simp))
  have hyb : y ≠ b := fun h => hvb (h ▸ (hv y).2 (by simp))
  have hzc : z ≠ c := fun h => hwc (h ▸ (hw z).2 (by simp))
  have hxu : u ∈ ends x := (hu x).2 (by simp)
  have hyv : v ∈ ends y := (hv y).2 (by simp)
  have hzw : w ∈ ends z := (hw z).2 (by simp)
  have hxy : x ≠ y := by
    rintro rfl
    exact hxc (hsimple (((Sym2.mem_and_mem_iff huv).1 ⟨hxu, hyv⟩).trans hc.symm))
  have hxz : x ≠ z := by
    rintro rfl
    exact hxb (hsimple (((Sym2.mem_and_mem_iff huw).1 ⟨hxu, hzw⟩).trans hb.symm))
  have hyz : y ≠ z := by
    rintro rfl
    exact hya (hsimple (((Sym2.mem_and_mem_iff hvw).1 ⟨hyv, hzw⟩).trans ha.symm))
  have hR : ∀ e, (e = a ∨ e = b ∨ e = c) → ∀ t ∈ ends e, t = u ∨ t = v ∨ t = w := by
    rintro e (rfl | rfl | rfl) t ht
    · rw [ha, Sym2.mem_iff] at ht; tauto
    · rw [hb, Sym2.mem_iff] at ht; tauto
    · rw [hc, Sym2.mem_iff] at ht; tauto
  obtain ⟨V', E', _, _, _, _, ends', i, π, x', y', z', hi, rfl, rfl, rfl, hends, hπ, hπv, hπw,
    hrange, hne, hcard, h1, h2, h3, h4⟩ := contract ends hloop hcub hconn hbridge u v w huv huw hvw
    a b c x y z hR hxy hxz hyz ⟨hxa, hxb, hxc⟩ ⟨hya, hyb, hyc⟩ ⟨hza, hzb, hzc⟩
    (by intro e he; rw [hu, hv, hw]; exact ext_tri he)
    (by
      rintro e he s t hst ⟨hs, ht⟩
      have hl := hloop e
      have hs' : s ∈ ends e := by simp [hst]
      have ht' : t ∈ ends e := by simp [hst]
      have hne : s ≠ t := by
        rintro rfl
        exact hl (by rw [hst]; simp)
      have key : ∀ (p q : V) (f : E), p ≠ q → ends f = s(p, q) → p ∈ ends e → q ∈ ends e → e = f :=
        fun p q f hpq hf hp hq => hsimple (((Sym2.mem_and_mem_iff hpq).1 ⟨hp, hq⟩).trans hf.symm)
      have k1 := key v w a hvw ha
      have k2 := key u w b huw hb
      have k3 := key u v c huv hc
      exact two_of_three (fun p => p ∈ ends e) u v w s t hs ht hne
        (fun h => he (Or.inr (Or.inr (k3 h.1 h.2)))) (fun h => he (Or.inr (Or.inl (k2 h.1 h.2))))
        (fun h => he (Or.inl (k1 h.1 h.2))) hs' ht')
  have hia : ∀ e', i e' ≠ a := fun e' h => hne e' (Or.inl h)
  have hib : ∀ e', i e' ≠ b := fun e' h => hne e' (Or.inr (Or.inl h))
  have hic : ∀ e', i e' ≠ c := fun e' h => hne e' (Or.inr (Or.inr h))
  refine ⟨V', E', _, _, _, _, ends', hcard, h1, h2, h3, h4,
    double_count ends ends' i hi (isCDC_finite ends) ?_⟩
  intro C' hC'
  obtain ⟨D₁, p1, p2, p3⟩ := tri_short ends ends' i π hi u v w a b c x' y' z' hends hπ hπv hπw
    hrange hR hab hac hbc hia hib hic (fun h => hxy (congrArg i h)) (fun h => hxz (congrArg i h))
    (fun h => hyz (congrArg i h)) hu hv hw C' hC'
  obtain ⟨D₂, q1, q2, q3⟩ := tri_long ends ends' i π hi u v w a b c x' y' z' hends hπ hπv hπw
    hrange hR hab hac hbc hia hib hic (fun h => hxy (congrArg i h)) (fun h => hxz (congrArg i h))
    (fun h => hyz (congrArg i h)) hu hv hw C' hC'
  exact ⟨D₁, D₂, p1, q1, fun h => q3 (h ▸ p3), p2, q2⟩

set_option maxHeartbeats 1600000 in
/-- A digon in a graph with at least four vertices doubles the number of covers. -/
private lemma digon_step {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : Loopless ends) (hcub : Cubic ends)
    (hconn : ConnectedWithout ends ∅) (hbridge : ∀ e : E, ConnectedWithout ends {e})
    (hcardV : 4 ≤ Fintype.card V) (a b : E) (hab : a ≠ b) (hends_ab : ends a = ends b) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq V') (_ : DecidableEq E')
      (ends' : E' → Sym2 V'), Fintype.card V' + 2 = Fintype.card V ∧
      Loopless ends' ∧ Cubic ends' ∧ ConnectedWithout ends' ∅ ∧
      (∀ e : E', ConnectedWithout ends' {e}) ∧ 2 * nu ends' ≤ nu ends := by
  obtain ⟨u, v, ha⟩ : ∃ u v, ends a = s(u, v) := by
    induction h : ends a using Sym2.ind with
    | _ p q => exact ⟨p, q, rfl⟩
  have hb : ends b = s(u, v) := hends_ab ▸ ha
  have huv : u ≠ v := by
    rintro rfl
    exact hloop a (by rw [ha]; simp)
  obtain ⟨x, hxa, hxb, hu⟩ := third ends hcub u a b hab (by simp [ha]) (by simp [hb])
  obtain ⟨c, hca, hcb, hv⟩ := third ends hcub v a b hab (by simp [ha]) (by simp [hb])
  have hxu : u ∈ ends x := (hu x).2 (by simp)
  have hcv : v ∈ ends c := (hv c).2 (by simp)
  have small2 : ∀ s : Finset V, s.card ≤ 3 → ¬ (∀ t, t ∈ s) := by
    intro s hs h
    have : Fintype.card V ≤ s.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (fun t _ => h t)
    omega
  have hxc : x ≠ c := by
    intro hxc
    rw [← hxc] at hcv
    have hx : ends x = s(u, v) := (Sym2.mem_and_mem_iff huv).1 ⟨hxu, hcv⟩
    refine small2 {u, v} (by rw [Finset.card_pair huv]; omega) (fun t => ?_)
    refine closed_all ends ∅ hconn (fun t => t ∈ ({u, v} : Finset V)) u (by simp) ?_ t
    intro e _ p q he hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    have hp' : p ∈ ends e := by simp [he]
    have hq' : q ∈ ends e := by simp [he]
    have : e = a ∨ e = b ∨ e = x := by
      rcases hp with rfl | rfl
      · exact (hu e).1 hp'
      · rw [hxc]
        exact (hv e).1 hp'
    rcases this with rfl | rfl | rfl
    · rw [ha, Sym2.mem_iff] at hq'; exact hq'
    · rw [hb, Sym2.mem_iff] at hq'; exact hq'
    · rw [hx, Sym2.mem_iff] at hq'; exact hq'
  obtain ⟨w, hcw⟩ := Sym2.mem_iff_exists.1 hcv
  have hvw : v ≠ w := by
    rintro rfl
    exact hloop c (by rw [hcw]; simp)
  have huc : u ∉ ends c := fun h => by
    rcases (hu c).1 h with h | h | h
    · exact hca h
    · exact hcb h
    · exact hxc h.symm
  have huw : u ≠ w := by
    rintro rfl
    exact huc (by rw [hcw]; simp)
  have hvx : v ∉ ends x := fun h => by
    rcases (hv x).1 h with h | h | h
    · exact hxa h
    · exact hxb h
    · exact hxc h
  have hwx : w ∉ ends x := by
    intro hwx
    have hx : ends x = s(u, w) := (Sym2.mem_and_mem_iff huw).1 ⟨hxu, hwx⟩
    obtain ⟨g, hgc, hgx, hw⟩ := third ends hcub w c x hxc.symm (by rw [hcw]; simp) hwx
    refine small2 {u, v, w} (Finset.card_le_three) (fun t => ?_)
    refine closed_all ends {g} (hbridge g) (fun t => t ∈ ({u, v, w} : Finset V)) u (by simp) ?_ t
    intro e heg p q he hp
    rw [Set.mem_singleton_iff] at heg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    have hp' : p ∈ ends e := by simp [he]
    have hq' : q ∈ ends e := by simp [he]
    have : e = a ∨ e = b ∨ e = c ∨ e = x := by
      rcases hp with rfl | rfl | rfl
      · have := (hu e).1 hp'; tauto
      · have := (hv e).1 hp'; tauto
      · have := (hw e).1 hp'; tauto
    rcases this with rfl | rfl | rfl | rfl
    · rw [ha, Sym2.mem_iff] at hq'; tauto
    · rw [hb, Sym2.mem_iff] at hq'; tauto
    · rw [hcw, Sym2.mem_iff] at hq'; tauto
    · rw [hx, Sym2.mem_iff] at hq'; tauto
  have hwa : w ∉ ends a := by simp [ha, huw.symm, hvw.symm]
  have hwb : w ∉ ends b := by simp [hb, huw.symm, hvw.symm]
  obtain ⟨y, z, hyc, hzc, hyz, hw⟩ : ∃ y z, y ≠ c ∧ z ≠ c ∧ y ≠ z ∧
      ∀ e, w ∈ ends e ↔ e = c ∨ e = y ∨ e = z := by
    have h := hcub w
    unfold deg at h
    obtain ⟨p, q, r, hpq, hpr, hqr, hs⟩ := Finset.card_eq_three.1 h
    have hm : ∀ e, w ∈ ends e ↔ e = p ∨ e = q ∨ e = r := by
      intro e
      have : e ∈ (Finset.univ : Finset E).filter (fun e => w ∈ ends e) ↔ w ∈ ends e := by simp
      rw [← this, hs]
      simp
    have hcw' : w ∈ ends c := by rw [hcw]; simp
    rcases (hm c).1 hcw' with rfl | rfl | rfl
    · exact ⟨q, r, hpq.symm, hpr.symm, hqr, hm⟩
    · exact ⟨p, r, hpq, hqr.symm, hpr, fun e => by rw [hm]; tauto⟩
    · exact ⟨p, q, hpr, hqr, hpq, fun e => by rw [hm]; tauto⟩
  have hyw : w ∈ ends y := (hw y).2 (by simp)
  have hzw : w ∈ ends z := (hw z).2 (by simp)
  have hya : y ≠ a := fun h => hwa (h ▸ hyw)
  have hyb : y ≠ b := fun h => hwb (h ▸ hyw)
  have hza : z ≠ a := fun h => hwa (h ▸ hzw)
  have hzb : z ≠ b := fun h => hwb (h ▸ hzw)
  have hxy : x ≠ y := fun h => hwx (h ▸ hyw)
  have hxz : x ≠ z := fun h => hwx (h ▸ hzw)
  have hR : ∀ e, (e = a ∨ e = b ∨ e = c) → ∀ t ∈ ends e, t = u ∨ t = v ∨ t = w := by
    rintro e (rfl | rfl | rfl) t ht
    · rw [ha, Sym2.mem_iff] at ht; tauto
    · rw [hb, Sym2.mem_iff] at ht; tauto
    · rw [hcw, Sym2.mem_iff] at ht; tauto
  obtain ⟨V', E', _, _, _, _, ends', i, π, x', y', z', hi, rfl, rfl, rfl, hends, hπ, hπv, hπw,
    hrange, hne, hcard, h1, h2, h3, h4⟩ := contract ends hloop hcub hconn hbridge u v w huv huw hvw
    a b c x y z hR hxy hxz hyz ⟨hxa, hxb, hxc⟩ ⟨hya, hyb, hyc⟩ ⟨hza, hzb, hzc⟩
    (by intro e he; rw [hu, hv, hw]; exact ext_dig he)
    (by
      rintro e he s t hst ⟨hs, ht⟩
      have hl := hloop e
      have hs' : s ∈ ends e := by simp [hst]
      have ht' : t ∈ ends e := by simp [hst]
      have hne : s ≠ t := by
        rintro rfl
        exact hl (by rw [hst]; simp)
      have k1 : v ∉ ends e := fun h => he (((hv e).1 h))
      have k2 : u ∈ ends e → w ∉ ends e := by
        intro h
        have : e = x := by
          rcases (hu e).1 h with h | h | h
          · exact absurd (Or.inl h) he
          · exact absurd (Or.inr (Or.inl h)) he
          · exact h
        rw [this]
        exact hwx
      exact two_of_three (fun p => p ∈ ends e) u v w s t hs ht hne
        (fun h => k1 h.2) (fun h => k2 h.1 h.2) (fun h => k1 h.1) hs' ht')
  have hia : ∀ e', i e' ≠ a := fun e' h => hne e' (Or.inl h)
  have hib : ∀ e', i e' ≠ b := fun e' h => hne e' (Or.inr (Or.inl h))
  have hic : ∀ e', i e' ≠ c := fun e' h => hne e' (Or.inr (Or.inr h))
  refine ⟨V', E', _, _, _, _, ends', hcard, h1, h2, h3, h4,
    double_count ends ends' i hi (isCDC_finite ends) ?_⟩
  intro C' hC'
  obtain ⟨D₁, p1, p2, p3, p4⟩ := dig_lift ends ends' i π hi u v w a b c x' y' z' hends hπ hπv hπw
    hrange hR hab hca.symm hcb.symm hia hib hic (fun h => hxy (congrArg i h))
    (fun h => hxz (congrArg i h)) (fun h => hyz (congrArg i h)) hu hv hw C' hC'
  obtain ⟨D₂, q1, q2, q3, q4⟩ := dig_lift ends ends' i π hi u v w b a c x' y' z' hends hπ hπv hπw
    (fun e => by have := hrange e; tauto) (fun e he => hR e (by tauto)) hab.symm hcb.symm hca.symm
    hib hia hic (fun h => hxy (congrArg i h))
    (fun h => hxz (congrArg i h)) (fun h => hyz (congrArg i h))
    (fun e => by rw [hu]; tauto) (fun e => by rw [hv]; tauto) hw C' hC'
  refine ⟨D₁, D₂, p1, q1, ?_, p2, q2⟩
  rintro rfl
  rw [p3] at q4
  exact one_ne_zero q4

-- Source: reductions/arxiv-2303.10615.R1.lean in lefttosolve2/open-math-agents (base cases)
private lemma sym2_card_filter_eq_two {V : Type} [Fintype V] [DecidableEq V]
    {z : Sym2 V} (hz : ¬ z.IsDiag) :
    (Finset.univ.filter (fun v : V => v ∈ z)).card = 2 := by
  induction z using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      intro h; subst h; exact hz rfl
    have hset : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hab]

private lemma cubic_handshaking {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hloop : Loopless ends) (hcub : Cubic ends) :
    2 * Fintype.card E = 3 * Fintype.card V := by
  have h1 : ∑ v : V, deg ends Finset.univ v = 3 * Fintype.card V := by
    calc ∑ v : V, deg ends Finset.univ v
        = ∑ _v : V, 3 := Finset.sum_congr rfl (fun v _ => hcub v)
      _ = 3 * Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h2 : ∑ v : V, deg ends Finset.univ v =
      ∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
  have h3 : ∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card = 2 * Fintype.card E := by
    calc ∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card
        = ∑ _e : E, 2 := Finset.sum_congr rfl (fun e _ => sym2_card_filter_eq_two (hloop e))
      _ = 2 * Fintype.card E := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

private lemma one_le_nu_of_exists {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (C : Multiset (Finset E)) (hC : IsCDC ends C) :
    1 ≤ nu ends := by
  unfold nu
  exact Nat.succ_le_of_lt ((Set.ncard_pos (isCDC_finite ends)).mpr ⟨C, hC⟩)

private lemma nu_card_two {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : Loopless ends) (hcub : Cubic ends)
    (hV : Fintype.card V = 2) :
    1 ≤ nu ends := by
  have hE : Fintype.card E = 3 := by
    have := cubic_handshaking hloop hcub
    omega
  obtain ⟨v0, v1, hv01, hVset⟩ := Finset.card_eq_two.mp (by simpa using hV : (Finset.univ : Finset V).card = 2)
  have hVmem : ∀ v : V, v = v0 ∨ v = v1 := by
    intro v
    have hv : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
    rw [hVset] at hv
    simpa using hv
  have h_ends : ∀ e : E, ends e = s(v0, v1) := by
    intro e
    induction he : ends e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        intro h; subst h; exact hloop e (by rw [he]; rfl)
      rcases hVmem a with rfl | rfl <;> rcases hVmem b with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · rw [Sym2.eq_swap]
      · exact absurd rfl hab
  have hpair : ∀ e f : E, e ≠ f → IsCircuit ends {e, f} := by
    intro e f hef
    refine ⟨⟨e, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
    · intro v
      have hsub : ∀ x ∈ ({e, f} : Finset E), v ∈ ends x := by
        intro x hx
        rw [h_ends x]
        rcases hVmem v with rfl | rfl <;> simp [Sym2.mem_iff]
      have hcard : ({e, f} : Finset E).card = 2 := Finset.card_pair hef
      right
      unfold deg
      rw [Finset.filter_true_of_mem hsub, hcard]
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Relation.ReflTransGen.refl
      · rw [Finset.mem_singleton] at hy'; subst hy'
        exact Relation.ReflTransGen.single ⟨hx, hy, v0, by rw [h_ends x]; simp, by rw [h_ends y]; simp⟩
      · rw [Finset.mem_singleton] at hx'; subst hx'
        exact Relation.ReflTransGen.single ⟨hx, hy, v0, by rw [h_ends x]; simp, by rw [h_ends y]; simp⟩
      · rw [Finset.mem_singleton] at hx' hy'; subst hx' hy'
        exact Relation.ReflTransGen.refl
  obtain ⟨e0, e1, e2, h01, h02, h12, hEset⟩ :
      ∃ e0 e1 e2 : E, e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 ∧ ∀ e : E, e = e0 ∨ e = e1 ∨ e = e2 := by
    obtain ⟨e0, e1, e2, h01, h02, h12, hset⟩ :=
      Finset.card_eq_three.mp (by simpa using hE : (Finset.univ : Finset E).card = 3)
    refine ⟨e0, e1, e2, h01, h02, h12, fun e => ?_⟩
    have he : e ∈ (Finset.univ : Finset E) := Finset.mem_univ e
    rw [hset] at he
    simpa using he
  let C : Multiset (Finset E) := {e0, e1} ::ₘ {e1, e2} ::ₘ {e2, e0} ::ₘ 0
  refine one_le_nu_of_exists ends C ⟨?_, ?_⟩
  · intro S hS
    simp only [C, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hS
    rcases hS with rfl | rfl | rfl
    · exact hpair e0 e1 h01
    · exact hpair e1 e2 h12
    · exact hpair e2 e0 h02.symm
  · intro e
    rcases hEset e with rfl | rfl | rfl <;>
      simp [C, Multiset.filter_singleton, h01, h02, h12, h01.symm, h02.symm, h12.symm]

/-- Simple triangle-free bridgeless cubic graphs that are 3-edge-colorable. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V),
    4 ≤ Fintype.card V → Loopless ends → Cubic ends → ConnectedWithout ends ∅ →
    (∀ e : E, ConnectedWithout ends {e}) →
    Function.Injective ends →
    (∀ (u v w : V) (a b c : E), u ≠ v → u ≠ w → v ≠ w →
      ¬ (ends a = s(v, w) ∧ ends b = s(u, w) ∧ ends c = s(u, v))) →
    (∃ c : E → Fin 3, ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) →
    2 ^ (Fintype.card V / 2 - 1) ≤ nu ends

/-- Simple triangle-free bridgeless cubic graphs that are not 3-edge-colorable. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V),
    4 ≤ Fintype.card V → Loopless ends → Cubic ends → ConnectedWithout ends ∅ →
    (∀ e : E, ConnectedWithout ends {e}) →
    Function.Injective ends →
    (∀ (u v w : V) (a b c : E), u ≠ v → u ≠ w → v ≠ w →
      ¬ (ends a = s(v, w) ∧ ends b = s(u, w) ∧ ends c = s(u, v))) →
    ¬ (∃ c : E → Fin 3, ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) →
    2 ^ (Fintype.card V / 2 - 1) ≤ nu ends

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_10615.main := by
  intro h1 h2
  have key : ∀ N : ℕ, ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (ends : E → Sym2 V), Fintype.card V = N →
      Loopless ends → Cubic ends → ConnectedWithout ends ∅ →
      (∀ e : E, ConnectedWithout ends {e}) →
      2 ^ (Fintype.card V / 2 - 1) ≤ nu ends := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro V E _ _ _ _ ends hN hloop hcub hconn hbridge
      have hhs := cubic_handshaking hloop hcub
      have step : 4 ≤ Fintype.card V →
          (∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq V')
            (_ : DecidableEq E') (ends' : E' → Sym2 V'), Fintype.card V' + 2 = Fintype.card V ∧
            Loopless ends' ∧ Cubic ends' ∧ ConnectedWithout ends' ∅ ∧
            (∀ e : E', ConnectedWithout ends' {e}) ∧ 2 * nu ends' ≤ nu ends) →
          2 ^ (Fintype.card V / 2 - 1) ≤ nu ends := by
        rintro h4 ⟨V', E', _, _, _, _, ends', hcard, p1, p2, p3, p4, p5⟩
        have h := ih (Fintype.card V') (by omega) V' E' ends' rfl p1 p2 p3 p4
        have he : Fintype.card V / 2 - 1 = (Fintype.card V' / 2 - 1) + 1 := by omega
        rw [he, pow_succ]
        omega
      by_cases hV0 : Fintype.card V = 0
      · have hpow : 2 ^ (Fintype.card V / 2 - 1) = 1 := by rw [hV0]; decide
        rw [hpow]
        refine one_le_nu_of_exists ends 0 ⟨fun _ h => by simp at h, fun e => ?_⟩
        have hE0 : Fintype.card E = 0 := by omega
        exact (Fintype.card_eq_zero_iff.mp hE0).elim e
      by_cases hV2 : Fintype.card V = 2
      · have hpow : 2 ^ (Fintype.card V / 2 - 1) = 1 := by rw [hV2]; decide
        rw [hpow]
        exact nu_card_two ends hloop hcub hV2
      have hV4 : 4 ≤ Fintype.card V := by omega
      by_cases hinj : Function.Injective ends
      · by_cases htri : ∀ (u v w : V) (a b c : E), u ≠ v → u ≠ w → v ≠ w →
            ¬ (ends a = s(v, w) ∧ ends b = s(u, w) ∧ ends c = s(u, v))
        · by_cases hc : (∃ c : E → Fin 3, ∀ e f : E, e ≠ f →
              (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
          · exact h1 V E ends hV4 hloop hcub hconn hbridge hinj htri hc
          · exact h2 V E ends hV4 hloop hcub hconn hbridge hinj htri hc
        · simp only [not_forall, not_not] at htri
          obtain ⟨u, v, w, a, b, c, huv, huw, hvw, ha, hb, hc⟩ := htri
          exact step hV4 (triangle_step ends hloop hcub hconn hbridge hinj u v w huv huw hvw a b c
            ha hb hc)
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨a, b, hE, hab⟩ := hinj
        exact step hV4 (digon_step ends hloop hcub hconn hbridge hV4 a b hab hE)
  intro V E _ _ _ _ ends hloop hcub hconn hbridge
  exact key _ V E ends rfl hloop hcub hconn hbridge

end OMA.R_arxiv_2303_10615_R2
