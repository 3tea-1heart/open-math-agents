import OMAStatements.S_mo_467094_c2

namespace OMA.P_mo_467094_c2

universe u

open Subgroup

/-- If `K` is normal, `K ⊔ N = ⊤` and `N` is commutative, then `K` contains the commutator. -/
lemma commutator_le_of_sup {G : Type u} [Group G] (K N : Subgroup G) [K.Normal]
    (hKN : K ⊔ N = ⊤) (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) : commutator G ≤ K := by
  rw [commutator_def, Subgroup.commutator_le]
  intro p _ q _
  have hp : p ∈ K ⊔ N := by rw [hKN]; trivial
  have hq : q ∈ K ⊔ N := by rw [hKN]; trivial
  obtain ⟨k, hk, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hp
  obtain ⟨k', hk', n', hn', rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hq
  rw [← QuotientGroup.eq_one_iff]
  have h1 : ((k : G) : G ⧸ K) = 1 := (QuotientGroup.eq_one_iff k).2 hk
  have h2 : ((k' : G) : G ⧸ K) = 1 := (QuotientGroup.eq_one_iff k').2 hk'
  have h3 : ((n : G) : G ⧸ K) * (n' : G) = (n' : G) * (n : G) := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hN n hn n' hn']
  rw [commutatorElement_def]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, h2, one_mul]
  rw [h3]; group

lemma exists_minimal_normal (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → M ≤ N → M = N := by
  obtain ⟨N, hN⟩ := (Set.toFinite {N : Subgroup G | N.Normal ∧ N ≠ ⊥}).exists_minimal
    ⟨⊤, inferInstance, top_ne_bot⟩
  exact ⟨N, hN.prop.1, hN.prop.2, fun M h1 h2 h3 => le_antisymm h3 (hN.le_of_le ⟨h1, h2⟩ h3)⟩

lemma key (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n → ∀ h : G,
    zpowers h ⊔ commutator G = ⊤ →
    ∃ c ∈ commutator G, normalClosure {c * h} = (⊤ : Subgroup G) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn h hh
  rcases subsingleton_or_nontrivial G with hs | hs
  · exact ⟨1, one_mem _, Subsingleton.elim _ _⟩
  obtain ⟨N, hNn, hN, hmin⟩ := exists_minimal_normal G
  have hsurj := QuotientGroup.mk'_surjective N
  have hcard : Nat.card (G ⧸ N) < n := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have h2 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).2 hN
    have h3 : 0 < Nat.card (G ⧸ N) := Nat.card_pos
    rw [← hn, h1]; nlinarith
  have hcomm : (commutator G).map (QuotientGroup.mk' N) = commutator (G ⧸ N) := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ hsurj]
  have hq : zpowers (QuotientGroup.mk' N h) ⊔ commutator (G ⧸ N) = ⊤ := by
    rw [← hcomm, ← MonoidHom.map_zpowers, ← Subgroup.map_sup, hh,
      Subgroup.map_top_of_surjective _ hsurj]
  obtain ⟨c', hc', hcl⟩ := ih _ hcard (G ⧸ N) rfl _ hq
  rw [← hcomm] at hc'
  obtain ⟨c, hc, rfl⟩ := hc'
  set g := c * h with hg
  set K := normalClosure {g} with hK
  have hgK : g ∈ K := subset_normalClosure rfl
  have hKN : K ⊔ N = ⊤ := by
    have h1 : K.map (QuotientGroup.mk' N) = ⊤ := by
      rw [hK, Subgroup.map_normalClosure _ _ hsurj, Set.image_singleton, hg, map_mul, hcl]
    have h2 := congrArg (Subgroup.comap (QuotientGroup.mk' N)) h1
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at h2
  by_cases hle : N ≤ K
  · exact ⟨c, hc, by rw [← hKN, sup_eq_left.2 hle]⟩
  have hdis : K ⊓ N = ⊥ := by
    by_contra hne
    exact hle (inf_eq_right.1 (hmin _ inferInstance hne inf_le_right))
  have hcom : ∀ x ∈ K, ∀ y ∈ N, x * y = y * x := fun x hx y hy =>
    Subgroup.commute_of_normal_of_disjoint K N inferInstance hNn (disjoint_iff.2 hdis) x y hx hy
  by_cases hab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x
  · have h1 := commutator_le_of_sup K N hKN hab
    refine ⟨c, hc, ?_⟩
    rw [← hK, eq_top_iff, ← hh, sup_le_iff, zpowers_le]
    refine ⟨?_, h1⟩
    have : h = c⁻¹ * g := by rw [hg]; group
    rw [this]
    exact mul_mem (inv_mem (h1 hc)) hgK
  push Not at hab
  obtain ⟨x, hx, y, hy, hxy⟩ := hab
  have hNN : ⁅N, N⁆ = N := by
    refine hmin _ inferInstance (fun hb => hxy ?_) (Subgroup.commutator_le_left N N)
    have := Subgroup.commutator_mem_commutator hx hy
    rw [hb, Subgroup.mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  have hNc : N ≤ commutator G := by
    rw [← hNN, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  refine ⟨x * c, mul_mem (hNc hx) hc, ?_⟩
  have e : x * c * h = x * g := by rw [hg, mul_assoc]
  rw [e]
  set L := normalClosure {x * g} with hL
  have hxL : x * g ∈ L := subset_normalClosure rfl
  have hw : x * y * x⁻¹ * y⁻¹ ∈ L := by
    have h1 : (x * g) * (y * (x * g)⁻¹ * y⁻¹) ∈ L :=
      mul_mem hxL (normalClosure_normal.conj_mem _ (inv_mem hxL) y)
    have h2 := hcom g hgK y hy
    have h3 : (x * g) * (y * (x * g)⁻¹ * y⁻¹) = x * y * x⁻¹ * y⁻¹ := by
      calc _ = x * (g * y) * g⁻¹ * x⁻¹ * y⁻¹ := by group
        _ = _ := by rw [h2]; group
    rwa [h3] at h1
  have hwN : x * y * x⁻¹ * y⁻¹ ∈ N :=
    mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  have hNL : N ≤ L := by
    refine inf_eq_right.1 (hmin (L ⊓ N) inferInstance (fun hb => hxy ?_) inf_le_right)
    have : x * y * x⁻¹ * y⁻¹ ∈ L ⊓ N := ⟨hw, hwN⟩
    rw [hb, Subgroup.mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  have hgL : g ∈ L := by
    have := mul_mem (inv_mem (hNL hx)) hxL
    rwa [inv_mul_cancel_left] at this
  rw [eq_top_iff, ← hKN, sup_le_iff]
  exact ⟨normalClosure_le_normal (Set.singleton_subset_iff.2 hgL), hNL⟩

lemma closure_conj {G : Type u} [Group G] (g : G) :
    closure (conjugatesOf g) = normalClosure {g} := by
  simp [normalClosure, Group.conjugatesOfSet]

lemma forward {G : Type u} [Group G] (g : G) (S : Set G) (hS : S ⊆ conjugatesOf g)
    (hc : closure S = ⊤) : IsCyclic (Abelianization G) := by
  have h1 : (⊤ : Subgroup G) ≤ (zpowers (Abelianization.of g)).comap Abelianization.of := by
    rw [← hc, closure_le]
    intro x hx
    obtain ⟨c, rfl⟩ := isConj_iff.1 (hS hx)
    have : Abelianization.of (c * g * c⁻¹) = Abelianization.of g := by
      rw [map_mul, map_mul, map_inv, mul_comm (Abelianization.of c), mul_inv_cancel_right]
    simp only [SetLike.mem_coe, Subgroup.mem_comap, this]
    exact mem_zpowers _
  refine ⟨Abelianization.of g, fun a => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  exact h1 (Subgroup.mem_top x)

lemma backward {G : Type u} [Group G] [Finite G] (hG : IsCyclic (Abelianization G)) :
    ∃ g : G, closure (conjugatesOf g) = ⊤ := by
  obtain ⟨a, ha⟩ := hG.exists_generator
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective a
  have hh : zpowers h ⊔ commutator G = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (ha (x : G ⧸ commutator G))
    have h1 : (h ^ k)⁻¹ * x ∈ commutator G := QuotientGroup.eq.1 hk
    have h2 : x = h ^ k * ((h ^ k)⁻¹ * x) := by group
    rw [h2]
    exact mul_mem (mem_sup_left (zpow_mem (mem_zpowers h) k)) (mem_sup_right h1)
  obtain ⟨c, _, hc⟩ := key _ G rfl h hh
  exact ⟨c * h, by rw [closure_conj, hc]⟩

end OMA.P_mo_467094_c2

open OMA.P_mo_467094_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_467094_c2.main := by
  intro G _ _
  refine ⟨⟨fun ⟨g, S, hS, hc⟩ => forward g S hS hc, fun h => ?_⟩,
    ⟨fun ⟨g, hc⟩ => forward g _ subset_rfl hc, backward⟩⟩
  obtain ⟨g, hg⟩ := backward h
  exact ⟨g, _, subset_rfl, hg⟩
