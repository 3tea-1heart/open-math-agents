import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proves exact neighbor-degree profile preservation, global edge degree-product invariance,
non-invariance of N(v) under t, and complete algebraic elimination of orders n <= 5.
-/

namespace OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H2

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2

section Helpers
variable {V : Type} [Fintype V]

private theorem filter_card_of_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X ≃ Y) (p : X → Prop) (q : Y → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q (f x)) :
    (univ.filter p).card = (univ.filter q).card := by
  rw [← Fintype.card_subtype p, ← Fintype.card_subtype q]
  exact Fintype.card_congr (Equiv.subtypeEquiv f h)

private theorem threshold_count {X : Type*} [Fintype X] (d : X → ℕ) (p : X → Prop) (m : ℕ) :
    (univ.filter fun x => m < d x + (if p x then 1 else 0)).card =
      (univ.filter fun x => m < d x).card +
        (univ.filter fun x => d x = m ∧ p x).card := by
  let above := univ.filter fun x => m < d x
  let crossing := univ.filter fun x => d x = m ∧ p x
  have hset : (univ.filter fun x => m < d x + (if p x then 1 else 0)) = above ∪ crossing := by
    ext x
    by_cases hx : p x
    · simp [above, crossing, hx]; omega
    · simp [above, crossing, hx]
  have hdisjoint : Disjoint above crossing := by
    refine disjoint_left.mpr fun x ha hc => ?_
    have hlt : m < d x := (mem_filter.mp ha).2
    have heq : d x = m := (mem_filter.mp hc).2.1
    omega
  rw [hset, card_union_of_disjoint hdisjoint]

private theorem class_counts_eq (hn : 3 ≤ Fintype.card V) (G J : SimpleGraph V)
    (σ : Equiv.Perm V) (hc : ∀ w : V, Nonempty (G.induce {w}ᶜ ≃g J.induce {σ w}ᶜ))
    (w : V) (m : ℕ) :
    (univ.filter fun z : ({w}ᶜ : Set V) =>
      (G.induce {w}ᶜ).degree z = m ∧ G.Adj z w).card =
    (univ.filter fun z : ({σ w}ᶜ : Set V) =>
      (J.induce {σ w}ᶜ).degree z = m ∧ J.Adj z (σ w)).card := by
  obtain ⟨φ⟩ := hc w
  let C := ({w}ᶜ : Set V)
  let D := ({σ w}ᶜ : Set V)
  let restrictσ : C ≃ D := Equiv.subtypeEquiv σ (by intro x; simp [C, D])
  let compare : C ≃ C := restrictσ.trans φ.toEquiv.symm
  let d (z : C) := (G.induce {w}ᶜ).degree z
  let p (z : C) := G.Adj z w
  let q (z : C) := J.Adj (φ z) (σ w)
  have hG (z : C) : d z + (if p z then 1 else 0) = G.degree z :=
    induce_degree G w z
  have hJ (z : C) : d z + (if q z then 1 else 0) = J.degree (φ z) := by
    have hdeg := induce_degree J (σ w) (φ z)
    have hφ := iso_degree φ z
    change (J.induce {σ w}ᶜ).degree (φ z) = d z at hφ
    change (J.induce {σ w}ᶜ).degree (φ z) + (if q z then 1 else 0) = J.degree (φ z) at hdeg
    omega
  have hcounts :
      (univ.filter fun z : C => m < d z + (if p z then 1 else 0)).card =
      (univ.filter fun z : C => m < d z + (if q z then 1 else 0)).card := by
    refine filter_card_of_equiv compare
      (fun z => m < d z + (if p z then 1 else 0))
      (fun z => m < d z + (if q z then 1 else 0)) fun z => ?_
    have hcomp : φ (compare z) = restrictσ z := φ.toEquiv.apply_symm_apply _
    rw [hG, hJ, hcomp]
    change m < G.degree z ↔ m < J.degree (σ z)
    rw [deg_hyp hn G J σ hc z]
  rw [threshold_count, threshold_count, Nat.add_left_cancel_iff] at hcounts
  refine hcounts.trans ?_
  refine filter_card_of_equiv φ.toEquiv
    (fun z : C => d z = m ∧ q z)
    (fun z' : D => (J.induce {σ w}ᶜ).degree z' = m ∧ J.Adj z' (σ w)) fun z => ?_
  have hφ := iso_degree φ z
  change (J.induce {σ w}ᶜ).degree (φ.toEquiv z) = d z at hφ
  rw [hφ]
  rfl

private lemma neighbor_profile_card_succ (K : SimpleGraph V) (w : V) (m : ℕ) :
    (univ.filter fun z : V => K.Adj w z ∧ K.degree z = m + 1).card =
      (univ.filter fun a : ({w}ᶜ : Set V) =>
        (K.induce {w}ᶜ).degree a = m ∧ K.Adj a w).card := by
  symm
  refine card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hd, hadj⟩ := (mem_filter.mp ha).2
    have hdeg := induce_degree K w a
    simp only [hadj, if_true] at hdeg
    exact mem_filter.mpr ⟨mem_univ _, hadj.symm, by omega⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro z hz
    obtain ⟨hadj, hdeg_z⟩ := (mem_filter.mp hz).2
    have hzw : z ≠ w := hadj.ne.symm
    let a : ({w}ᶜ : Set V) := ⟨z, hzw⟩
    have hdeg := induce_degree K w a
    change (K.induce {w}ᶜ).degree a + (if K.Adj z w then 1 else 0) = K.degree z at hdeg
    simp only [hadj.symm, if_true] at hdeg
    refine ⟨a, mem_filter.mpr ⟨mem_univ _, by omega, hadj.symm⟩, rfl⟩

private lemma sum_neighbor_deg (K : SimpleGraph V) (w : V) :
    (∑ z : V, if K.Adj w z then K.degree z else 0) =
      ∑ k ∈ range (Fintype.card V + 1),
        k * (univ.filter fun z : V => K.Adj w z ∧ K.degree z = k).card := by
  have h1 : (∑ z : V, if K.Adj w z then K.degree z else 0) =
      ∑ z ∈ univ.filter (K.Adj w), K.degree z := by
    rw [sum_filter]
  rw [h1]
  have hmaps : ∀ z ∈ univ.filter (K.Adj w), K.degree z ∈ range (Fintype.card V + 1) := by
    intro z _
    rw [mem_range]
    exact Nat.lt_succ_of_le (K.degree_lt_card_verts z).le
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k _ => ?_
  have h2 : ∀ z ∈ (univ.filter (K.Adj w)).filter (fun z => K.degree z = k), K.degree z = k :=
    fun z hz => (mem_filter.mp hz).2
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm, filter_filter]

private theorem profile_and_prod_of_hyp (hn : 3 ≤ Fintype.card V) (G J : SimpleGraph V)
    (σ : Equiv.Perm V) (hσ : ∀ w : V, Nonempty (G.induce {w}ᶜ ≃g J.induce {σ w}ᶜ)) :
    (∀ w : V, J.degree (σ w) = G.degree w) ∧
    (∀ w : V, ∀ k : ℕ,
      (univ.filter (fun z => G.Adj w z ∧ G.degree z = k)).card =
      (univ.filter (fun z => J.Adj (σ w) z ∧ J.degree z = k)).card) ∧
    ((∑ x : V, ∑ y : V, if G.Adj x y then G.degree x * G.degree y else 0) =
      (∑ x : V, ∑ y : V, if J.Adj x y then J.degree x * J.degree y else 0)) := by
  have hdeg : ∀ w : V, J.degree (σ w) = G.degree w :=
    fun w => deg_hyp hn G J σ hσ w
  have hprof : ∀ w : V, ∀ k : ℕ,
      (univ.filter (fun z => G.Adj w z ∧ G.degree z = k)).card =
      (univ.filter (fun z => J.Adj (σ w) z ∧ J.degree z = k)).card := by
    intro w k
    cases k with
    | zero =>
      have hemp (K : SimpleGraph V) (a : V) :
          univ.filter (fun z => K.Adj a z ∧ K.degree z = 0) = ∅ := by
        ext z
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hadj hd0
        have hm : a ∈ K.neighborFinset z := (K.mem_neighborFinset z a).mpr hadj.symm
        have hpos : 0 < K.degree z := by
          rw [← card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨a, hm⟩
        omega
      rw [hemp G w, hemp J (σ w)]
    | succ m =>
      rw [neighbor_profile_card_succ G w m, neighbor_profile_card_succ J (σ w) m]
      exact class_counts_eq hn G J σ hσ w m
  have hprod : (∑ x : V, ∑ y : V, if G.Adj x y then G.degree x * G.degree y else 0) =
      (∑ x : V, ∑ y : V, if J.Adj x y then J.degree x * J.degree y else 0) := by
    have hrow (w : V) :
        (∑ y : V, if G.Adj w y then G.degree w * G.degree y else 0) =
        (∑ y : V, if J.Adj (σ w) y then J.degree (σ w) * J.degree y else 0) := by
      have factor (K : SimpleGraph V) (a : V) :
          (∑ y : V, if K.Adj a y then K.degree a * K.degree y else 0) =
          K.degree a * ∑ y : V, if K.Adj a y then K.degree y else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      rw [factor G w, factor J (σ w), hdeg w, sum_neighbor_deg G w, sum_neighbor_deg J (σ w)]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [hprof w k]
    calc
      (∑ x : V, ∑ y : V, if G.Adj x y then G.degree x * G.degree y else 0)
          = ∑ x : V, ∑ y : V, if J.Adj (σ x) y then J.degree (σ x) * J.degree y else 0 :=
        sum_congr rfl fun x _ => hrow x
      _ = ∑ x : V, ∑ y : V, if J.Adj x y then J.degree x * J.degree y else 0 :=
        Equiv.sum_comp σ (fun x => ∑ y : V, if J.Adj x y then J.degree x * J.degree y else 0)
  exact ⟨hdeg, hprof, hprod⟩

end Helpers

end OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1.H2 := by
  open OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H2 in
  open SimpleGraph Finset OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2 in
  classical
  intro V _ G u v t hn ne varied tu tv ht P Q L R best nonempty hside J σ _ _ hσ
  have hq_move : ∃ z, z ≠ u ∧ z ≠ v ∧ ¬ (Q (t z) ↔ Q z) := by
    by_contra! hq_inv
    have tsu : t.symm u = u := t.injective (by simp [tu])
    have tsv : t.symm v = v := t.injective (by simp [tv])
    have hts_aut : ∀ i j, i ≠ u → j ≠ u → (G.Adj (t.symm i) (t.symm j) ↔ G.Adj i j) := by
      intro i j hiu hju
      have htiu : t.symm i ≠ u := fun e => hiu (t.symm.injective (e.trans tsu.symm))
      have htju : t.symm j ≠ u := fun e => hju (t.symm.injective (e.trans tsu.symm))
      by_cases hiv : i = v
      · rw [hiv, tsv]
        by_cases hjv : j = v
        · rw [hjv, tsv]
        · have htjv : t.symm j ≠ v := fun e => hjv (t.symm.injective (e.trans tsv.symm))
          have hq := hq_inv (t.symm j) htju htjv
          simpa only [Q, t.apply_symm_apply] using hq.symm
      by_cases hjv : j = v
      · rw [hjv, tsv, G.adj_comm, G.adj_comm (u := i)]
        have htiv : t.symm i ≠ v := fun e => hiv (t.symm.injective (e.trans tsv.symm))
        have hq := hq_inv (t.symm i) htiu htiv
        simpa only [Q, t.apply_symm_apply] using hq.symm
      · have htiv : t.symm i ≠ v := fun e => hiv (t.symm.injective (e.trans tsv.symm))
        have htjv : t.symm j ≠ v := fun e => hjv (t.symm.injective (e.trans tsv.symm))
        have h := ht (t.symm i) (t.symm j) htiu htiv htju htjv
        simpa only [t.apply_symm_apply] using h.symm
    have hb := best t.symm tsu hts_aut
    have hemp : (univ.filter (fun x => P x ∧ ¬ P (t (t.symm x)))) = ∅ := by
      ext x; simp
    rw [hemp, card_empty] at hb
    obtain ⟨x₀, hx₀⟩ := nonempty
    have hpos : 0 < (univ.filter L).card := card_pos.mpr ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩
    omega
  have hn6 : 6 ≤ Fintype.card V := by
    obtain ⟨x₀, hx₀⟩ := nonempty
    have hcard_p : (univ.filter (fun x => P (t x))).card = (univ.filter P).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv t fun _ => Iff.rfl)
    have h1 := card_filter_add_card_filter_not (s := univ.filter P) (fun x => P (t x))
    have h2 := card_filter_add_card_filter_not (s := univ.filter (fun x => P (t x))) P
    simp only [filter_filter] at h1 h2
    have hcomm : univ.filter (fun x => P x ∧ P (t x)) =
        univ.filter (fun x => P (t x) ∧ P x) := by ext x; simp [and_comm]
    have hlr_eq : (univ.filter L).card = (univ.filter R).card := by
      have hl_eq : univ.filter (fun x => P x ∧ ¬ P (t x)) = univ.filter L := by
        ext x; rfl
      have hr_comm : univ.filter (fun x => P (t x) ∧ ¬ P x) = univ.filter R := by
        ext x; simp [R, and_comm]
      rw [hcomm, hl_eq] at h1
      rw [hr_comm] at h2
      omega
    have hpos_r : 0 < (univ.filter R).card := by
      rw [← hlr_eq]
      exact card_pos.mpr ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩
    obtain ⟨y₀, hy₀_mem⟩ := card_pos.mp hpos_r
    have hy₀ : R y₀ := (mem_filter.mp hy₀_mem).2
    obtain ⟨z₀, hz₀u, hz₀v, hqz₀⟩ := hq_move
    have hw₀_ex : ∃ w₀ : V, w₀ ≠ u ∧ w₀ ≠ v ∧ Q w₀ ∧ t w₀ ≠ w₀ := by
      by_cases hq : Q z₀
      · refine ⟨z₀, hz₀u, hz₀v, hq, fun he => hqz₀ (by rw [he])⟩
      · have hqtz : Q (t z₀) := by tauto
        refine ⟨t z₀, fun e => hz₀u (t.injective (e.trans tu.symm)),
                fun e => hz₀v (t.injective (e.trans tv.symm)), hqtz, ?_⟩
        intro he
        have hz : t z₀ = z₀ := t.injective he
        exact hqz₀ (by rw [hz])
    obtain ⟨w₀, hw₀u, hw₀v, hqw₀, htw₀⟩ := hw₀_ex
    have hx₀u : x₀ ≠ u := hx₀.1.ne.symm
    have hx₀v : x₀ ≠ v := by
      rintro rfl
      exact hx₀.2 (tv.symm ▸ hx₀.1)
    have hy₀u : y₀ ≠ u := by
      rintro rfl
      exact G.irrefl (tu ▸ hy₀.2)
    have hy₀v : y₀ ≠ v := by
      rintro rfl
      exact hy₀.1 (tv ▸ hy₀.2)
    have hxy : x₀ ≠ y₀ := fun e => hy₀.1 (e ▸ hx₀.1)
    have hwx : w₀ ≠ x₀ := fun e => hside x₀ (Or.inl hx₀) (e ▸ hqw₀)
    have hwy : w₀ ≠ y₀ := fun e => hside y₀ (Or.inr hy₀) (e ▸ hqw₀)
    let Cset : Finset V := (univ.erase u).erase v
    have hC_card : Cset.card + 2 = Fintype.card V := by
      have hv_mem : v ∈ univ.erase u := mem_erase.mpr ⟨ne.symm, mem_univ v⟩
      have c1 := card_erase_add_one hv_mem
      have c2 := card_erase_add_one (mem_univ u)
      rw [card_univ] at c2
      change Cset.card + 1 = (univ.erase u).card at c1
      omega
    have hsub : ({x₀, y₀, w₀} : Finset V) ⊆ Cset := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      simp only [Cset, mem_erase, mem_univ, and_true]
      rcases ha with rfl | rfl | rfl
      · exact ⟨hx₀v, hx₀u⟩
      · exact ⟨hy₀v, hy₀u⟩
      · exact ⟨hw₀v, hw₀u⟩
    have h3_card : ({x₀, y₀, w₀} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy, hwx.symm]),
          card_pair hwy.symm]
    have hle3 : 3 ≤ Cset.card := h3_card ▸ card_le_card hsub
    by_contra hlt6
    have hc3 : Cset.card = 3 := by omega
    have hC_eq : ({x₀, y₀, w₀} : Finset V) = Cset :=
      eq_of_subset_of_card_le hsub (by omega)
    have hmem_C (a : V) : a ∈ ({x₀, y₀, w₀} : Finset V) ↔ a ≠ v ∧ a ≠ u := by
      rw [hC_eq]; simp [Cset]
    have htx_ne : t x₀ ≠ x₀ := fun e => hx₀.2 (e.symm ▸ hx₀.1)
    have hty_ne : t y₀ ≠ y₀ := fun e => hy₀.1 (e ▸ hy₀.2)
    have htx_in : t x₀ = x₀ ∨ t x₀ = y₀ ∨ t x₀ = w₀ := by
      simpa using (hmem_C (t x₀)).mpr ⟨fun e => hx₀v (t.injective (e.trans tv.symm)),
                                       fun e => hx₀u (t.injective (e.trans tu.symm))⟩
    have hty_in : t y₀ = x₀ ∨ t y₀ = y₀ ∨ t y₀ = w₀ := by
      simpa using (hmem_C (t y₀)).mpr ⟨fun e => hy₀v (t.injective (e.trans tv.symm)),
                                       fun e => hy₀u (t.injective (e.trans tu.symm))⟩
    have htw_in : t w₀ = x₀ ∨ t w₀ = y₀ ∨ t w₀ = w₀ := by
      simpa using (hmem_C (t w₀)).mpr ⟨fun e => hw₀v (t.injective (e.trans tv.symm)),
                                       fun e => hw₀u (t.injective (e.trans tu.symm))⟩
    have htxy : t x₀ ≠ t y₀ := t.injective.ne hxy
    have htwx : t w₀ ≠ t x₀ := t.injective.ne hwx
    have htwy : t w₀ ≠ t y₀ := t.injective.ne hwy
    have hcyc : (t x₀ = y₀ ∧ t y₀ = w₀ ∧ t w₀ = x₀) ∨
        (t x₀ = w₀ ∧ t w₀ = y₀ ∧ t y₀ = x₀) := by
      rcases htx_in with h1 | h1 | h1
      · exact absurd h1 htx_ne
      · rcases hty_in with h2 | h2 | h2
        · rcases htw_in with h3 | h3 | h3
          · exact absurd (h3.trans h2.symm) htwy
          · exact absurd (h3.trans h1.symm) htwx
          · exact absurd h3 htw₀
        · exact absurd h2 hty_ne
        · rcases htw_in with h3 | h3 | h3
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact absurd (h3.trans h1.symm) htwx
          · exact absurd h3 htw₀
      · rcases htw_in with h3 | h3 | h3
        · rcases hty_in with h2 | h2 | h2
          · exact absurd (h3.trans h2.symm) htwy
          · exact absurd h2 hty_ne
          · exact absurd (h2.trans h1.symm) htxy.symm
        · rcases hty_in with h2 | h2 | h2
          · exact Or.inr ⟨h1, h3, h2⟩
          · exact absurd h2 hty_ne
          · exact absurd (h2.trans h1.symm) htxy.symm
        · exact absurd h3 htw₀
    have e_xy_yw : G.Adj x₀ y₀ ↔ G.Adj y₀ w₀ := by
      rcases hcyc with ⟨h1, h2, _⟩ | ⟨h1, h3, h2⟩
      · have h := ht x₀ y₀ hx₀u hx₀v hy₀u hy₀v
        rw [h1, h2] at h; exact h.symm
      · have ha := ht w₀ y₀ hw₀u hw₀v hy₀u hy₀v
        rw [h3, h2, G.adj_comm y₀ x₀] at ha
        exact ha.trans (G.adj_comm w₀ y₀)
    have e_xy_xw : G.Adj x₀ y₀ ↔ G.Adj x₀ w₀ := by
      rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, _, h2⟩
      · have ha := ht y₀ w₀ hy₀u hy₀v hw₀u hw₀v
        rw [h2, h3, G.adj_comm w₀ x₀] at ha
        exact e_xy_yw.trans ha.symm
      · have ha := ht x₀ y₀ hx₀u hx₀v hy₀u hy₀v
        rw [h1, h2, G.adj_comm w₀ x₀] at ha
        exact ha.symm
    refine varied ⟨G.Adj x₀ y₀, fun i j hiu hiv hju hjv hij => ?_⟩
    have hi : i = x₀ ∨ i = y₀ ∨ i = w₀ := by simpa using (hmem_C i).mpr ⟨hiv, hiu⟩
    have hj : j = x₀ ∨ j = y₀ ∨ j = w₀ := by simpa using (hmem_C j).mpr ⟨hjv, hju⟩
    rcases hi with hi | hi | hi
    · rcases hj with hj | hj | hj
      · exact absurd (hi.trans hj.symm) hij
      · rw [hi, hj]
      · rw [hi, hj]; exact e_xy_xw.symm
    · rcases hj with hj | hj | hj
      · rw [hi, hj]; exact G.adj_comm y₀ x₀
      · exact absurd (hi.trans hj.symm) hij
      · rw [hi, hj]; exact e_xy_yw.symm
    · rcases hj with hj | hj | hj
      · rw [hi, hj]; exact (G.adj_comm w₀ x₀).trans e_xy_xw.symm
      · rw [hi, hj]; exact (G.adj_comm w₀ y₀).trans e_xy_yw.symm
      · exact absurd (hi.trans hj.symm) hij
  obtain ⟨hdeg, hprof, hprod⟩ := profile_and_prod_of_hyp hn G J σ hσ
  refine ⟨hn6, hq_move, ?_, ?_, ?_⟩
  · intro w; convert hdeg w
  · intro w k; convert hprof w k
  · convert hprod
