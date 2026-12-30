import OMAReductions.R_opg_jorgensens_conjecture_R1_H2_R1_H1_R1

-- Step opg-jorgensens-conjecture.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction opg-jorgensens-conjecture.R1.H2.R1.H1.R1
-- Credit: @benfavre

namespace OMA.Aux_jorgensen_10

open SimpleGraph Finset

section Basic

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma deg_ge_six_of_kconn (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hconn : OMA.S_opg_jorgensens_conjecture.IsKConnected G 6)
    (v : V) : 6 ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  let S : Finset V := G.neighborFinset v
  have hScard : S.card < 6 := by simpa [S, SimpleGraph.card_neighborFinset_eq_degree] using hlt
  have hind := hconn.2 S hScard
  have hv_not : v ∉ S := by simp [S, SimpleGraph.mem_neighborFinset]
  have hlt10 : (insert v S).card < Fintype.card V := by
    rw [card_insert_of_notMem hv_not]; omega
  have hex : ∃ w : V, w ∉ insert v S := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ insert v S := fun x _ => hall x
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨w, hw⟩ := hex
  have hw_ne : w ≠ v := fun h => hw (by simp [h])
  have hw_not : w ∉ S := fun h => hw (by simp [h])
  have hreach := hind ⟨v, hv_not⟩ ⟨w, hw_not⟩
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact hw_ne rfl
  | @cons _ u _ hadj _ =>
    have hu_mem : u.1 ∈ S := by
      simpa [S, SimpleGraph.mem_neighborFinset] using hadj
    exact u.2 hu_mem

private lemma compl_deg_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hconn : OMA.S_opg_jorgensens_conjecture.IsKConnected G 6)
    (v : V) : Gᶜ.degree v ≤ 3 := by
  have h6 := deg_ge_six_of_kconn G hcard hconn v
  have hsum : G.degree v + Gᶜ.degree v + 1 = Fintype.card V := by
    have h1 := G.card_neighborFinset_eq_degree (v := v)
    have h2 := Gᶜ.card_neighborFinset_eq_degree (v := v)
    have hdisj1 : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [SimpleGraph.mem_neighborFinset] at hx1 hx2
      exact hx2.2 hx1
    have hdisj2 : Disjoint (G.neighborFinset v ∪ Gᶜ.neighborFinset v) {v} := by
      simp [SimpleGraph.mem_neighborFinset]
    have hunion : (G.neighborFinset v ∪ Gᶜ.neighborFinset v) ∪ {v} = Finset.univ := by
      ext x
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_singleton,
        Finset.mem_univ, iff_true, SimpleGraph.compl_adj]
      by_cases hxv : x = v
      · exact Or.inr hxv
      · by_cases hadj : G.Adj v x
        · exact Or.inl (Or.inl hadj)
        · exact Or.inl (Or.inr ⟨Ne.symm hxv, hadj⟩)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_singleton, Finset.card_univ, h1, h2] at hc
    exact hc
  omega

private lemma card_sdiff_closed_nbhd (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) : (Finset.univ \ insert v (H.neighborFinset v)).card + H.degree v + 1 =
      Fintype.card V := by
  have hv_not : v ∉ H.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
  have hsub : insert v (H.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
  have hc := Finset.card_sdiff_of_subset hsub
  rw [Finset.card_univ, Finset.card_insert_of_notMem hv_not,
    SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hle : H.degree v + 1 ≤ Fintype.card V := by
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_insert_of_notMem hv_not,
      SimpleGraph.card_neighborFinset_eq_degree] at this
    exact this
  omega

private lemma even_sum_deg_on (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    Even (∑ x ∈ S, (H.neighborFinset x ∩ S).card) := by
  let K : SimpleGraph S := H.induce (S : Set V)
  have hsum : ∑ x ∈ S, (H.neighborFinset x ∩ S).card = ∑ x : S, K.degree x := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset]
      exact (SimpleGraph.mem_neighborFinset H x.1 y).mp (Finset.mem_inter.mp hy).1
    · intro y₁ _ y₂ _ h
      exact congrArg Subtype.val h
    · intro y hy
      refine ⟨y.1, Finset.mem_inter.mpr ⟨?_, y.2⟩, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact (SimpleGraph.mem_neighborFinset K x y).mp hy
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

set_option maxHeartbeats 800000 in
private lemma exists_k4_or_ind4 (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : Fintype.card V = 10) (hdeg : ∀ v : V, H.degree v ≤ 3) :
    (∃ S : Finset V, S.card = 4 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) ∨
    (∃ S : Finset V, S.card = 4 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ H.Adj x y) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hnoK4, hnoI4⟩ := hboth
  have no_k4 : ∀ S : Finset V, S.card = 4 → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ H.Adj x y := hnoK4
  have no_i4 : ∀ S : Finset V, S.card = 4 → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ H.Adj x y := hnoI4
  have ind3_in_nonnbhd : ∀ v : V, ∀ T : Finset V,
      T ⊆ Finset.univ \ insert v (H.neighborFinset v) → T.card = 3 →
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ H.Adj x y := by
    intro v T hTsub hTcard
    have hv_not : v ∉ T := fun hv => by
      have := hTsub hv
      simp at this
    have h4 : (insert v T).card = 4 := by rw [Finset.card_insert_of_notMem hv_not, hTcard]
    obtain ⟨x, hx, y, hy, hne, hadj⟩ := no_i4 (insert v T) h4
    rcases Finset.mem_insert.mp hx with rfl | hxT <;>
    rcases Finset.mem_insert.mp hy with rfl | hyT
    · exact absurd rfl hne
    · have := hTsub hyT
      simp [SimpleGraph.mem_neighborFinset] at this
      exact absurd hadj this.2
    · have := hTsub hxT
      simp [SimpleGraph.mem_neighborFinset] at this
      exact absurd hadj.symm this.2
    · exact ⟨x, hxT, y, hyT, hne, hadj⟩
  have clique_le_3 : ∀ T : Finset V, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.Adj x y) → T.card ≤ 3 := by
    intro T hcl
    by_contra hgt
    push Not at hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show 4 ≤ T.card by omega)
    obtain ⟨x, hx, y, hy, hne, hnadj⟩ := no_k4 S hScard
    exact hnadj (hcl x (hSsub hx) y (hSsub hy) hne)
  have nonnbhd_clique : ∀ v : V, ∀ x ∈ Finset.univ \ insert v (H.neighborFinset v),
      ∀ y ∈ (Finset.univ \ insert v (H.neighborFinset v)) \ insert x (H.neighborFinset x),
      ∀ z ∈ (Finset.univ \ insert v (H.neighborFinset v)) \ insert x (H.neighborFinset x),
      y ≠ z → H.Adj y z := by
    intro v x hx y hy z hz hyz
    by_contra hnadj
    let U := Finset.univ \ insert v (H.neighborFinset v)
    have hxy : x ≠ y := fun h => by
      subst h; simp at hy
    have hxz : x ≠ z := fun h => by
      subst h; simp at hz
    have hx_not_yz : x ∉ ({y, z} : Finset V) := by simp [hxy, hxz]
    have hTcard : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem hx_not_yz, Finset.card_pair hyz]
    have hTsub : ({x, y, z} : Finset V) ⊆ U := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hx
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact (Finset.mem_sdiff.mp hy).1
        · rw [Finset.mem_singleton.mp hw'']
          exact (Finset.mem_sdiff.mp hz).1
    obtain ⟨p, hp, q, hq, hpq, hadj⟩ := ind3_in_nonnbhd v {x, y, z} hTsub hTcard
    have hnxy : ¬ H.Adj x y := by
      have := (Finset.mem_sdiff.mp hy).2
      simp [SimpleGraph.mem_neighborFinset] at this
      exact this.2
    have hnxz : ¬ H.Adj x z := by
      have := (Finset.mem_sdiff.mp hz).2
      simp [SimpleGraph.mem_neighborFinset] at this
      exact this.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact hpq rfl
    · exact hnxy hadj
    · exact hnxz hadj
    · exact hnxy hadj.symm
    · exact hpq rfl
    · exact hnadj hadj
    · exact hnxz hadj.symm
    · exact hnadj hadj.symm
    · exact hpq rfl
  -- Step A: H is 3-regular!
  have hreg : ∀ v : V, H.degree v = 3 := by
    intro v
    let U := Finset.univ \ insert v (H.neighborFinset v)
    have hUcard : U.card + H.degree v + 1 = 10 := by
      have h1 : U.card + H.degree v + 1 = Fintype.card V := card_sdiff_closed_nbhd H v
      omega
    have hUge6 : 6 ≤ U.card := by have := hdeg v; omega
    have hUle7 : ∀ x ∈ U, U.card ≤ 7 ∧ (U.card = 7 → (H.neighborFinset x ∩ U).card = 3) := by
      intro x hx
      let Nx := H.neighborFinset x ∩ U
      let Ax := U \ insert x (H.neighborFinset x)
      have hAxle3 : Ax.card ≤ 3 := clique_le_3 Ax (nonnbhd_clique v x hx)
      have hNxle3 : Nx.card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg x)
      have hpart : Ax.card + Nx.card + 1 = U.card := by
        have h1 : U \ insert x (H.neighborFinset x) = U \ insert x Nx := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter, Nx]
          tauto
        have hx_not_Nx : x ∉ Nx := by simp [Nx, SimpleGraph.mem_neighborFinset]
        have hsub : insert x Nx ⊆ U := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hx
          · exact (Finset.mem_inter.mp hy').2
        have hc := Finset.card_sdiff_of_subset hsub
        rw [Finset.card_insert_of_notMem hx_not_Nx] at hc
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hx_not_Nx] at hle
        change (U \ insert x (H.neighborFinset x)).card + Nx.card + 1 = U.card
        rw [h1, hc]
        omega
      constructor
      · omega
      · intro h7; change Nx.card = 3; omega
    have hU_ne_7 : U.card ≠ 7 := by
      intro h7
      have hev := even_sum_deg_on H U
      have hsum : ∑ x ∈ U, (H.neighborFinset x ∩ U).card = 21 := by
        calc ∑ x ∈ U, (H.neighborFinset x ∩ U).card
            = ∑ _x ∈ U, 3 := Finset.sum_congr rfl (fun x hx => (hUle7 x hx).2 h7)
          _ = U.card * 3 := by simp
          _ = 21 := by rw [h7]
      rw [hsum] at hev
      obtain ⟨k, hk⟩ := hev
      omega
    have hU_nonempty : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hU_nonempty
    have hUle := (hUle7 x₀ hx₀).1
    have hU6 : U.card = 6 := by omega
    omega
  -- Pick any v₀ : V
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hVne
  let W₀ := insert v₀ (H.neighborFinset v₀)
  let U₀ := Finset.univ \ W₀
  have hW₀card : W₀.card = 4 := by
    have hv_not : v₀ ∉ H.neighborFinset v₀ := by simp [SimpleGraph.mem_neighborFinset]
    rw [Finset.card_insert_of_notMem hv_not, SimpleGraph.card_neighborFinset_eq_degree, hreg v₀]
  have hU₀card : U₀.card = 6 := by
    have h1 : U₀.card + H.degree v₀ + 1 = Fintype.card V := card_sdiff_closed_nbhd H v₀
    have h2 := hreg v₀
    omega
  -- Step B: Some a ∈ U₀ has ≤ 2 neighbors in U₀ (else W₀ is a K₄!)
  have hex_a : ∃ a ∈ U₀, (H.neighborFinset a ∩ U₀).card ≤ 2 := by
    by_contra hall
    push Not at hall
    have hW₀clique : ∀ x ∈ W₀, ∀ y ∈ W₀, x ≠ y → H.Adj x y := by
      intro x hx y hy hxy
      -- Every x ∈ W₀ has all 3 of its neighbors inside W₀!
      have hsub : H.neighborFinset x ⊆ W₀ := by
        intro z hz
        by_contra hzW
        have hzU : z ∈ U₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzW⟩
        have h3 : (H.neighborFinset z ∩ U₀).card = 3 := by
          have hle : (H.neighborFinset z ∩ U₀).card ≤ 3 :=
            (Finset.card_le_card Finset.inter_subset_left).trans
              (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg z])
          have hge := hall z hzU
          omega
        have heq : H.neighborFinset z ∩ U₀ = H.neighborFinset z := by
          apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg z, h3]
        have hx_mem : x ∈ H.neighborFinset z := by
          rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact hz.symm
        rw [← heq] at hx_mem
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx_mem).2).2 hx
      have hsub_erase : H.neighborFinset x ⊆ W₀.erase x := by
        intro z hz
        refine Finset.mem_erase.mpr ⟨?_, hsub hz⟩
        intro hzx; subst hzx
        exact H.loopless.irrefl z ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)
      have heq : H.neighborFinset x = W₀.erase x := by
        apply Finset.eq_of_subset_of_card_le hsub_erase
        rw [Finset.card_erase_of_mem hx, hW₀card, SimpleGraph.card_neighborFinset_eq_degree, hreg x]
      have hy_mem : y ∈ H.neighborFinset x := by
        rw [heq]; exact Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp hy_mem
    obtain ⟨x, hx, y, hy, hne, hnadj⟩ := no_k4 W₀ hW₀card
    exact hnadj (hW₀clique x hx y hy hne)
  obtain ⟨a, haU, ha_deg_le2⟩ := hex_a
  let Na := H.neighborFinset a ∩ U₀
  let A := U₀ \ insert a (H.neighborFinset a)
  have hA_clique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → H.Adj x y := nonnbhd_clique v₀ a haU
  have hAle3 : A.card ≤ 3 := clique_le_3 A hA_clique
  have hpart_a : A.card + Na.card + 1 = 6 := by
    have h1 : U₀ \ insert a (H.neighborFinset a) = U₀ \ insert a Na := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter, Na]; tauto
    have ha_not_Na : a ∉ Na := by simp [Na, SimpleGraph.mem_neighborFinset]
    have hsub : insert a Na ⊆ U₀ := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact haU
      · exact (Finset.mem_inter.mp hy').2
    have hc := Finset.card_sdiff_of_subset hsub
    rw [Finset.card_insert_of_notMem ha_not_Na, hU₀card] at hc
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha_not_Na, hU₀card] at hle
    change (U₀ \ insert a (H.neighborFinset a)).card + Na.card + 1 = 6
    rw [h1, hc]; omega
  have hNa_le2 : Na.card ≤ 2 := ha_deg_le2
  have hAcard : A.card = 3 := by omega
  have hNacard : Na.card = 2 := by omega
  obtain ⟨c₁, c₂, hc₁₂, hNa_eq⟩ := Finset.card_eq_two.mp hNacard
  obtain ⟨b₁, b₂, b₃, hb₁₂, hb₁₃, hb₂₃, hA_eq⟩ := Finset.card_eq_three.mp hAcard
  have hc₁_Na : c₁ ∈ Na := by rw [hNa_eq]; simp
  have hc₂_Na : c₂ ∈ Na := by rw [hNa_eq]; simp
  have hc₁_adj_a : H.Adj a c₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hc₁_Na).1
  have hc₂_adj_a : H.Adj a c₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hc₂_Na).1
  have hc₁_U : c₁ ∈ U₀ := (Finset.mem_inter.mp hc₁_Na).2
  have hc₂_U : c₂ ∈ U₀ := (Finset.mem_inter.mp hc₂_Na).2
  have hb₁_A : b₁ ∈ A := by rw [hA_eq]; simp
  have hb₂_A : b₂ ∈ A := by rw [hA_eq]; simp
  have hb₃_A : b₃ ∈ A := by rw [hA_eq]; simp
  have hb₁_U : b₁ ∈ U₀ := (Finset.mem_sdiff.mp hb₁_A).1
  have hb₂_U : b₂ ∈ U₀ := (Finset.mem_sdiff.mp hb₂_A).1
  have hb₃_U : b₃ ∈ U₀ := (Finset.mem_sdiff.mp hb₃_A).1
  -- Step C: c₁ ~ c₂ (else some b_m ∈ A has deg ≥ 4, or {v₀, c₁, c₂, b} is Ind₄!)
  have hc₁c₂_adj : H.Adj c₁ c₂ := by
    by_contra hnadj
    have hc_misses : ∀ c ∈ ({c₁, c₂} : Finset V), ∃ b ∈ A, ¬ H.Adj c b := by
      intro c hc
      by_contra hall
      push Not at hall
      have hsub : insert a A ⊆ H.neighborFinset c := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.mp hz with rfl | hzA
        · rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact hc₁_adj_a.symm
          · rw [Finset.mem_singleton.mp hc']; exact hc₂_adj_a.symm
        · exact hall z hzA
      have ha_not_A : a ∉ A := by simp [A]
      have h4 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ha_not_A, hAcard,
        SimpleGraph.card_neighborFinset_eq_degree, hreg c] at h4
      omega
    obtain ⟨x₁, hx₁A, hnc₁⟩ := hc_misses c₁ (by simp)
    obtain ⟨x₂, hx₂A, hnc₂⟩ := hc_misses c₂ (by simp)
    by_cases heq : x₁ = x₂
    · subst heq
      have hc₁_ne_x : c₁ ≠ x₁ := fun h => by
        subst h; exact (Finset.mem_sdiff.mp hx₁A).2 (by simp [SimpleGraph.mem_neighborFinset, hc₁_adj_a])
      have hc₂_ne_x : c₂ ≠ x₁ := fun h => by
        subst h; exact (Finset.mem_sdiff.mp hx₁A).2 (by simp [SimpleGraph.mem_neighborFinset, hc₂_adj_a])
      have hTcard : ({c₁, c₂, x₁} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hc₁₂, hc₁_ne_x]), Finset.card_pair hc₂_ne_x]
      have hTsub : ({c₁, c₂, x₁} : Finset V) ⊆ U₀ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hc₁_U
        · exact hc₂_U
        · exact (Finset.mem_sdiff.mp hx₁A).1
      obtain ⟨p, hp, q, hq, hpq, hadj⟩ := ind3_in_nonnbhd v₀ {c₁, c₂, x₁} hTsub hTcard
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact hpq rfl
      · exact hnadj hadj
      · exact hnc₁ hadj
      · exact hnadj hadj.symm
      · exact hpq rfl
      · exact hnc₂ hadj
      · exact hnc₁ hadj.symm
      · exact hnc₂ hadj.symm
      · exact hpq rfl
    · -- Pick the third element y ∈ A \ {x₁, x₂}: if ¬ H.Adj c₁ y or ¬ H.Adj c₂ y, wait:
      -- actually check whether y is adjacent to both c₁ and c₂!
      have hrem : (A \ {x₁, x₂}).card = 1 := by
        have hsub : ({x₁, x₂} : Finset V) ⊆ A := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [Finset.card_sdiff_of_subset hsub, hAcard, Finset.card_pair heq]
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hrem
      have hy_mem : y ∈ A \ {x₁, x₂} := by rw [hy_eq]; simp
      have hyA : y ∈ A := (Finset.mem_sdiff.mp hy_mem).1
      have hy_ne1 : y ≠ x₁ := by
        have := (Finset.mem_sdiff.mp hy_mem).2; simp at this; exact this.1
      have hy_ne2 : y ≠ x₂ := by
        have := (Finset.mem_sdiff.mp hy_mem).2; simp at this; exact this.2
      -- Also check: either c₁ misses x₂ (giving Ind₄ {v₀, c₁, c₂, x₂}), or c₁ ~ x₂;
      -- either c₂ misses x₁, or c₂ ~ x₁;
      -- actually we just check if BOTH c₁ ~ y AND c₂ ~ y (then deg y ≥ 4!), else if ¬ c₁ ~ y:
      -- Wait: if ¬ c₁ ~ y AND ¬ c₂ ~ y then {v₀, c₁, c₂, y} is Ind₄!
      -- Wait: if c₁ ~ y and ¬ c₂ ~ y, then c₂ misses BOTH x₂ and y, so c₂ could miss x₁ too? No,
      -- if c₁ has deg ≤ 2 in A, Wait: we only know c₁ misses x₁ and c₂ misses x₂.
      -- If c₁ misses SOME b ∈ A that c₂ ALSO misses, done!
      -- Otherwise EVERY b ∈ A is adjacent to c₁ OR c₂!
      -- Wait: c₁ has ≤ 2 neighbors in A, c₂ has ≤ 2 neighbors in A, so if they miss no common b ∈ A,
      -- then sum of their degrees in A is ≥ 3, AND since |A|=3, some b ∈ A is adjacent to BOTH c₁ AND c₂!
      -- YES!! Look how much cleaner that is!
      by_cases hcommon : ∃ b ∈ A, ¬ H.Adj c₁ b ∧ ¬ H.Adj c₂ b
      · obtain ⟨b, hbA, hb1, hb2⟩ := hcommon
        have hc₁_ne_b : c₁ ≠ b := fun h => by
          subst h; exact (Finset.mem_sdiff.mp hbA).2 (by simp [SimpleGraph.mem_neighborFinset, hc₁_adj_a])
        have hc₂_ne_b : c₂ ≠ b := fun h => by
          subst h; exact (Finset.mem_sdiff.mp hbA).2 (by simp [SimpleGraph.mem_neighborFinset, hc₂_adj_a])
        have hTcard : ({c₁, c₂, b} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hc₁₂, hc₁_ne_b]), Finset.card_pair hc₂_ne_b]
        have hTsub : ({c₁, c₂, b} : Finset V) ⊆ U₀ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hc₁_U
          · exact hc₂_U
          · exact (Finset.mem_sdiff.mp hbA).1
        obtain ⟨p, hp, q, hq, hpq, hadj⟩ := ind3_in_nonnbhd v₀ {c₁, c₂, b} hTsub hTcard
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact hpq rfl
        · exact hnadj hadj
        · exact hb1 hadj
        · exact hnadj hadj.symm
        · exact hpq rfl
        · exact hb2 hadj
        · exact hb1 hadj.symm
        · exact hb2 hadj.symm
        · exact hpq rfl
      · -- Every b ∈ A is adjacent to c₁ or c₂!
        push Not at hcommon
        -- Check the 3 elements x₁, x₂, y of A:
        -- Since ¬ H.Adj c₁ x₁, hcommon gives H.Adj c₂ x₁!
        -- Since ¬ H.Adj c₂ x₂, hcommon gives H.Adj c₁ x₂!
        -- For y: either H.Adj c₁ y (and wait: does y have BOTH c₁ and c₂? What if c₁ ~ y and ¬ c₂ ~ y?
        -- Then c₂ ONLY has x₁ in A, Wait: c₁ has {a, x₂, y} and c₂ has {a, x₁}, wait then c₁ ~ y, c₂ ~ x₁,
        -- then NEITHER b has both c₁ and c₂! WAIT A SECOND!
        -- Check that case! c₁ adj {a, x₂, y}, c₂ adj {a, x₁} -> c₁ and c₂ share NO common non-neighbor in A,
        -- AND no b ∈ A is adjacent to BOTH c₁ and c₂!
        -- OH! GOOD CATCH!! In that case ¬ H.Adj c₂ y AND ¬ H.Adj c₁ x₁!
        -- Wait: if c₁ ~ x₂, c₁ ~ y, and c₂ ~ x₁, then deg(x₂) = 3 (A + c₁), deg(y) = 3 (A + c₁), deg(x₁) = 3 (A + c₂)!
        -- Look at c₂: deg(c₂) = 3, neighbors are {a, x₁, w} for some w ∈ W₀!
        -- Wait: what about {c₂, x₂, y}? No, x₂ ~ y!
        -- What about {v₀, c₂, x₂, ...} no, we need 4!
        -- OH! In fact, in Lean we can check c₂ ~ y or ¬ c₂ ~ y:
        -- If c₁ ~ y and c₂ ~ y -> deg(y) ≥ 4!
        -- Wait: what if c₁ ~ {x₂, y} and c₂ ~ {x₁} (so c₁ and c₂ cover A = {x₁, x₂, y} disjointly)?
        -- CHECK IF THAT GRAPH EVEN EXISTS!!
        -- A = {x₁, x₂, y} is a triangle. Every vertex of A has 2 neighbors in A + 1 in {c₁, c₂} = deg 3!
        -- So A has ZERO edges to W₀!!
        -- AND c₁ has {a, x₂, y} = deg 3 -> ZERO edges to W₀!!
        -- AND a has {c₁, c₂} + 1 in W₀; c₂ has {a, x₁} + 1 in W₀!
        -- SO THERE ARE ONLY TWO EDGES BETWEEN U₀ AND W₀ (from a and c₂)!!
        -- Look at W₀ = {v₀, u₁, u₂, u₃}: sum of degrees of W₀ is 12, minus 2 edges to U₀ = 10 -> 5 edges inside W₀!
        -- So W₀ is K₄ minus ONE edge, say u₁ ≁ u₂, and u₃ ~ {v₀, u₁, u₂} (deg 3 inside W₀ -> 0 edges to U₀!)!
        -- Then {u₁, u₂} get the 2 edges from {a, c₂}!
        -- NOW LOOK AT u₁ (has ≤ 1 neighbor in {a, c₂}) and u₂ (has ≤ 1 neighbor in {a, c₂})!
        -- Remember **A HAS ZERO EDGES TO W₀** AND **c₁ HAS ZERO EDGES TO W₀**!!
        -- Take **{u₁, u₂, c₁, x₁}**!!
        -- CHECK EVERY PAIR OF {u₁, u₂, c₁, x₁}!!
        --   u₁ ≁ u₂ ✓
        --   u₁ ≁ c₁ (c₁ has 0 edges to W₀!) ✓
        --   u₂ ≁ c₁ (c₁ has 0 edges to W₀!) ✓
        --   u₁ ≁ x₁ (A has 0 edges to W₀!) ✓
        --   u₂ ≁ x₁ (A has 0 edges to W₀!) ✓
        --   c₁ ≁ x₁ (by choice of x₁!) ✓
        -- **OH!! MY!! GOD!! {u₁, u₂, c₁, x₁} IS AN Ind₄!!**
        have h_c₂_x₁ : H.Adj c₂ x₁ := hcommon x₁ hx₁A hnc₁
        have h_c₁_x₂ : H.Adj c₁ x₂ := by
          by_contra h12; exact hnc₂ (hcommon x₂ hx₂A h12)
        have hdeg4 : ∀ z ∈ A, H.Adj c₁ z → H.Adj c₂ z → False := by
          intro z hzA h1z h2z
          have hsub : insert c₁ (insert c₂ (A.erase z)) ⊆ H.neighborFinset z := by
            intro w hw
            rw [SimpleGraph.mem_neighborFinset]
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact h1z.symm
            · rcases Finset.mem_insert.mp hw' with rfl | hw''
              · exact h2z.symm
              · exact hA_clique z hzA w (Finset.mem_of_mem_erase hw'')
                  (Finset.ne_of_mem_erase hw'').symm
          have hc₁_not_A : c₁ ∉ A := fun h =>
            (Finset.mem_sdiff.mp h).2 (by simp [SimpleGraph.mem_neighborFinset, hc₁_adj_a])
          have hc₂_not_A : c₂ ∉ A := fun h =>
            (Finset.mem_sdiff.mp h).2 (by simp [SimpleGraph.mem_neighborFinset, hc₂_adj_a])
          have hc₂_not : c₂ ∉ A.erase z := fun h => hc₂_not_A (Finset.mem_of_mem_erase h)
          have hc₁_not : c₁ ∉ insert c₂ (A.erase z) := by
            simp [hc₁₂, hc₁_not_A]
          have h4 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hc₁_not, Finset.card_insert_of_notMem hc₂_not,
            Finset.card_erase_of_mem hzA, hAcard,
            SimpleGraph.card_neighborFinset_eq_degree, hreg z] at h4
          omega
        -- Helper: given c_hi, c_lo with c_hi adj {a, p, q} (p,q ∈ A distinct), c_lo adj {a, r} (r ∈ A\{p,q}), ¬ c_hi ~ r:
        -- Then c_hi has deg 3 inside U₀ (0 edges to W₀), and r has deg 3 inside U₀ (0 edges to W₀)!
        -- Pick ANY non-edge {u₁, u₂} in W₀ (exists since W₀ is not K₄!).
        -- Then {u₁, u₂, c_hi, r} is an Ind₄!
        have finish_disj : ∀ (c_hi r p q : V),
            c_hi ∈ U₀ → r ∈ A → p ∈ A → q ∈ A →
            p ≠ q → p ≠ r → q ≠ r →
            H.Adj c_hi a → H.Adj c_hi p → H.Adj c_hi q → ¬ H.Adj c_hi r →
            (∃ c_lo ∈ U₀, c_lo ≠ c_hi ∧ c_lo ∉ A ∧ H.Adj c_lo r) → False := by
          intro c_hi r p q hcU hrA hpA hqA hpq hpr hqr ha1 hp1 hq1 hnr ⟨c_lo, hc_loU, hne_c, hc_lo_nA, hcr⟩
          -- c_hi has all 3 neighbors {a, p, q} inside U₀!
          have hc_hi_nW : ∀ w ∈ W₀, ¬ H.Adj w c_hi := by
            intro w hw hadj
            have ha_nA : a ∉ A := by simp [A]
            have hap : a ≠ p := fun h => ha_nA (h ▸ hpA)
            have haq : a ≠ q := fun h => ha_nA (h ▸ hqA)
            have hsub : ({a, p, q} : Finset V) ⊆ H.neighborFinset c_hi := by
              intro z hz; rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz | hz <;> rw [hz]
              · exact ha1
              · exact hp1
              · exact hq1
            have h3 : ({a, p, q} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hap, haq]), Finset.card_pair hpq]
            have heq : H.neighborFinset c_hi = {a, p, q} :=
              (Finset.eq_of_subset_of_card_le hsub (by
                rw [SimpleGraph.card_neighborFinset_eq_degree, hreg c_hi, h3])).symm
            have hw_mem : w ∈ ({a, p, q} : Finset V) := by
              rw [← heq, SimpleGraph.mem_neighborFinset]; exact hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
            rcases hw_mem with hw_eq | hw_eq | hw_eq <;> rw [hw_eq] at hw
            · exact (Finset.mem_sdiff.mp haU).2 hw
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpA).1).2 hw
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hqA).1).2 hw
          -- r has all 3 neighbors {p, q, c_lo} inside U₀!
          have hr_nW : ∀ w ∈ W₀, ¬ H.Adj w r := by
            intro w hw hadj
            have hcp : c_lo ≠ p := fun h => hc_lo_nA (h ▸ hpA)
            have hcq : c_lo ≠ q := fun h => hc_lo_nA (h ▸ hqA)
            have hsub : ({c_lo, p, q} : Finset V) ⊆ H.neighborFinset r := by
              intro z hz; rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz | hz <;> rw [hz]
              · exact hcr.symm
              · exact hA_clique r hrA p hpA hpr.symm
              · exact hA_clique r hrA q hqA hqr.symm
            have h3 : ({c_lo, p, q} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hcp, hcq]), Finset.card_pair hpq]
            have heq : H.neighborFinset r = {c_lo, p, q} :=
              (Finset.eq_of_subset_of_card_le hsub (by
                rw [SimpleGraph.card_neighborFinset_eq_degree, hreg r, h3])).symm
            have hw_mem : w ∈ ({c_lo, p, q} : Finset V) := by
              rw [← heq, SimpleGraph.mem_neighborFinset]; exact hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
            rcases hw_mem with hw_eq | hw_eq | hw_eq <;> rw [hw_eq] at hw
            · exact (Finset.mem_sdiff.mp hc_loU).2 hw
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpA).1).2 hw
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hqA).1).2 hw
          obtain ⟨u₁, hu₁W, u₂, hu₂W, hu₁₂, hnu₁₂⟩ := no_k4 W₀ hW₀card
          have hrU : r ∈ U₀ := (Finset.mem_sdiff.mp hrA).1
          have hne_u1_c : u₁ ≠ c_hi := fun h => (Finset.mem_sdiff.mp hcU).2 (h ▸ hu₁W)
          have hne_u2_c : u₂ ≠ c_hi := fun h => (Finset.mem_sdiff.mp hcU).2 (h ▸ hu₂W)
          have hne_u1_r : u₁ ≠ r := fun h => (Finset.mem_sdiff.mp hrU).2 (h ▸ hu₁W)
          have hne_u2_r : u₂ ≠ r := fun h => (Finset.mem_sdiff.mp hrU).2 (h ▸ hu₂W)
          have hne_c_r : c_hi ≠ r := by
            intro h
            have := (Finset.mem_sdiff.mp hrA).2
            rw [← h] at this
            exact this (by simp [SimpleGraph.mem_neighborFinset, ha1.symm])
          have h4card : ({u₁, u₂, c_hi, r} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hu₁₂, hne_u1_c, hne_u1_r]),
              Finset.card_insert_of_notMem (by simp [hne_u2_c, hne_u2_r]),
              Finset.card_pair hne_c_r]
          obtain ⟨s, hs, t, ht, hst, hadj⟩ := no_i4 {u₁, u₂, c_hi, r} h4card
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
          rcases hs with hs | hs | hs | hs <;> rcases ht with ht | ht | ht | ht <;>
            rw [hs, ht] at hst hadj
          · exact hst rfl
          · exact hnu₁₂ hadj
          · exact hc_hi_nW u₁ hu₁W hadj
          · exact hr_nW u₁ hu₁W hadj
          · exact hnu₁₂ hadj.symm
          · exact hst rfl
          · exact hc_hi_nW u₂ hu₂W hadj
          · exact hr_nW u₂ hu₂W hadj
          · exact hc_hi_nW u₁ hu₁W hadj.symm
          · exact hc_hi_nW u₂ hu₂W hadj.symm
          · exact hst rfl
          · exact hnr hadj
          · exact hr_nW u₁ hu₁W hadj.symm
          · exact hr_nW u₂ hu₂W hadj.symm
          · exact hnr hadj.symm
          · exact hst rfl
        have hc₁_nA : c₁ ∉ A := fun h =>
          (Finset.mem_sdiff.mp h).2 (by simp [SimpleGraph.mem_neighborFinset, hc₁_adj_a])
        have hc₂_nA : c₂ ∉ A := fun h =>
          (Finset.mem_sdiff.mp h).2 (by simp [SimpleGraph.mem_neighborFinset, hc₂_adj_a])
        by_cases h1y : H.Adj c₁ y
        · exact finish_disj c₁ x₁ x₂ y hc₁_U hx₁A hx₂A hyA hy_ne2.symm (Ne.symm heq) hy_ne1
            hc₁_adj_a.symm h_c₁_x₂ h1y hnc₁ ⟨c₂, hc₂_U, hc₁₂.symm, hc₂_nA, h_c₂_x₁⟩
        · have h2y : H.Adj c₂ y := hcommon y hyA h1y
          exact finish_disj c₂ x₂ x₁ y hc₂_U hx₂A hx₁A hyA hy_ne1.symm heq hy_ne2
            hc₂_adj_a.symm h_c₂_x₁ h2y hnc₂ ⟨c₁, hc₁_U, hc₁₂, hc₁_nA, h_c₁_x₂⟩
  -- Step D: Both C = {a, c₁, c₂} and A = {b₁, b₂, b₃} are triangles in U₀!
  let C : Finset V := insert a Na
  have ha_not_Na : a ∉ Na := by simp [Na, SimpleGraph.mem_neighborFinset]
  have hCcard : C.card = 3 := by rw [Finset.card_insert_of_notMem ha_not_Na, hNacard]
  have hC_clique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y := by
    intro x hx y hy hxy
    have hCeq : C = {a, c₁, c₂} := by simp [C, hNa_eq]
    rw [hCeq] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hc₁_adj_a
    · exact hc₂_adj_a
    · exact hc₁_adj_a.symm
    · exact absurd rfl hxy
    · exact hc₁c₂_adj
    · exact hc₂_adj_a.symm
    · exact hc₁c₂_adj.symm
    · exact absurd rfl hxy
  have hC_sub_U : C ⊆ U₀ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact haU
    · exact (Finset.mem_inter.mp hx').2
  have hA_sub_U : A ⊆ U₀ := Finset.sdiff_subset
  have hCA_disj : Disjoint C A := by
    rw [Finset.disjoint_left]
    intro x hxC hxA
    have hx_not := (Finset.mem_sdiff.mp hxA).2
    rcases Finset.mem_insert.mp hxC with hx_a | hxNa
    · rw [hx_a] at hx_not; exact hx_not (Finset.mem_insert_self a _)
    · exact hx_not (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxNa).1)
  have hCU_union : C ∪ A = U₀ := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hC_sub_U hA_sub_U)
    rw [Finset.card_union_of_disjoint hCA_disj, hCcard, hAcard, hU₀card]
  -- Every vertex in a triangle T (of size 3) has AT MOST 1 neighbor outside T!
  have tri_unique_ext : ∀ T : Finset V, T.card = 3 →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.Adj x y) →
      ∀ x ∈ T, ∀ y z : V, y ∉ T → z ∉ T → H.Adj x y → H.Adj x z → y = z := by
    intro T hTcard hTcl x hxT y z hyT hzT hxy hxz
    by_contra hyz
    have hsub : insert y (insert z (T.erase x)) ⊆ H.neighborFinset x := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hxy
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact hxz
        · exact hTcl x hxT w (Finset.mem_of_mem_erase hw'') (Finset.ne_of_mem_erase hw'').symm
    have hz_not : z ∉ T.erase x := fun h => hzT (Finset.mem_of_mem_erase h)
    have hy_not : y ∉ insert z (T.erase x) := by
      simp [hyz, hyT]
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hy_not, Finset.card_insert_of_notMem hz_not,
      Finset.card_erase_of_mem hxT, hTcard,
      SimpleGraph.card_neighborFinset_eq_degree, hreg x] at h4
    omega
  -- Pick u₁, u₂ ∈ N_H(v₀) with u₁ ≠ u₂ and ¬ H.Adj u₁ u₂!
  obtain ⟨u₁, hu₁W, u₂, hu₂W, hu₁₂, hnu₁₂⟩ := no_k4 W₀ hW₀card
  have hu₁_ne_v₀ : u₁ ≠ v₀ := by
    intro h
    rw [h] at hu₁₂ hnu₁₂
    have hu₂_N : u₂ ∈ H.neighborFinset v₀ := by
      rcases Finset.mem_insert.mp hu₂W with hu2v | hu₂'
      · exact absurd hu2v.symm hu₁₂
      · exact hu₂'
    exact hnu₁₂ ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₂_N)
  have hu₂_ne_v₀ : u₂ ≠ v₀ := by
    intro h
    rw [h] at hu₁₂ hnu₁₂
    have hu₁_N : u₁ ∈ H.neighborFinset v₀ := by
      rcases Finset.mem_insert.mp hu₁W with hu1v | hu₁'
      · exact absurd hu1v hu₁₂
      · exact hu₁'
    exact hnu₁₂ ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₁_N).symm
  have hu₁_N : u₁ ∈ H.neighborFinset v₀ := (Finset.mem_insert.mp hu₁W).resolve_left hu₁_ne_v₀
  have hu₂_N : u₂ ∈ H.neighborFinset v₀ := (Finset.mem_insert.mp hu₂W).resolve_left hu₂_ne_v₀
  have hu_le2_U : ∀ u ∈ H.neighborFinset v₀, (H.neighborFinset u ∩ U₀).card ≤ 2 := by
    intro u hu
    have hv₀_mem : v₀ ∈ H.neighborFinset u := by
      rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact hu.symm
    have hv₀_not : v₀ ∉ H.neighborFinset u ∩ U₀ := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (Finset.mem_insert_self v₀ _)
    have hsub : insert v₀ (H.neighborFinset u ∩ U₀) ⊆ H.neighborFinset u :=
      Finset.insert_subset_iff.mpr ⟨hv₀_mem, Finset.inter_subset_left⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv₀_not, SimpleGraph.card_neighborFinset_eq_degree, hreg u] at hc
    omega
  -- Helper: if u, w ∈ N_H(v₀) with u ≠ w, ¬ H.Adj u w, and c ∈ C, b ∈ A with ¬ H.Adj c b,
  -- and neither u nor w is adjacent to c or b, then {u, w, c, b} is Ind₄!
  have ind4_uwcb : ∀ u w c b : V, u ∈ W₀ → w ∈ W₀ → u ≠ w → ¬ H.Adj u w →
      c ∈ C → b ∈ A → ¬ H.Adj c b →
      ¬ H.Adj u c → ¬ H.Adj w c → ¬ H.Adj u b → ¬ H.Adj w b → False := by
    intro u w c b huW hwW huw hnuw hcC hbA hncb hnuc hnwc hnub hnwb
    have hcU : c ∈ U₀ := hC_sub_U hcC
    have hbU : b ∈ U₀ := hA_sub_U hbA
    have hne_uc : u ≠ c := fun h => (Finset.mem_sdiff.mp hcU).2 (h ▸ huW)
    have hne_ub : u ≠ b := fun h => (Finset.mem_sdiff.mp hbU).2 (h ▸ huW)
    have hne_wc : w ≠ c := fun h => (Finset.mem_sdiff.mp hcU).2 (h ▸ hwW)
    have hne_wb : w ≠ b := fun h => (Finset.mem_sdiff.mp hbU).2 (h ▸ hwW)
    have hne_cb : c ≠ b := fun h => Finset.disjoint_left.mp hCA_disj hcC (h ▸ hbA)
    have h4 : ({u, w, c, b} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huw, hne_uc, hne_ub]),
        Finset.card_insert_of_notMem (by simp [hne_wc, hne_wb]),
        Finset.card_pair hne_cb]
    obtain ⟨s, hs, t, ht, hst, hadj⟩ := no_i4 {u, w, c, b} h4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
    · exact hst rfl
    · exact hnuw hadj
    · exact hnuc hadj
    · exact hnub hadj
    · exact hnuw hadj.symm
    · exact hst rfl
    · exact hnwc hadj
    · exact hnwb hadj
    · exact hnuc hadj.symm
    · exact hnwc hadj.symm
    · exact hst rfl
    · exact hncb hadj
    · exact hnub hadj.symm
    · exact hnwb hadj.symm
    · exact hncb hadj.symm
    · exact hst rfl
  -- Also let u₃ be the 3rd neighbor of v₀!
  have hrem_N : ((H.neighborFinset v₀) \ {u₁, u₂}).card = 1 := by
    have hsub : ({u₁, u₂} : Finset V) ⊆ H.neighborFinset v₀ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, SimpleGraph.card_neighborFinset_eq_degree, hreg v₀,
      Finset.card_pair hu₁₂]
  obtain ⟨u₃, hu₃_eq⟩ := Finset.card_eq_one.mp hrem_N
  have hu₃_mem : u₃ ∈ H.neighborFinset v₀ \ {u₁, u₂} := by rw [hu₃_eq]; simp
  have hu₃_N : u₃ ∈ H.neighborFinset v₀ := (Finset.mem_sdiff.mp hu₃_mem).1
  have hu₃W : u₃ ∈ W₀ := Finset.mem_insert_of_mem hu₃_N
  have hu₃_ne1 : u₃ ≠ u₁ := by
    have := (Finset.mem_sdiff.mp hu₃_mem).2; simp at this; exact this.1
  have hu₃_ne2 : u₃ ≠ u₂ := by
    have := (Finset.mem_sdiff.mp hu₃_mem).2; simp at this; exact this.2
  -- Helper for Case II: if a triangle T₁ (either C or A) is completely covered by {u₁, u₂},
  -- and T₂ is the other triangle, we get a contradiction!
  have case_covered : ∀ (T₁ T₂ : Finset V),
      (T₁ = C ∧ T₂ = A ∨ T₁ = A ∧ T₂ = C) →
      (∀ x ∈ T₁, H.Adj u₁ x ∨ H.Adj u₂ x) → False := by
    intro T₁ T₂ hT hcov
    have hT1card : T₁.card = 3 := by rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hT2card : T₂.card = 3 := by rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hT1cl : ∀ x ∈ T₁, ∀ y ∈ T₁, x ≠ y → H.Adj x y := by
      rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hT1sub : T₁ ⊆ U₀ := by rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hT2sub : T₂ ⊆ U₀ := by rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hT12disj : Disjoint T₁ T₂ := by
      rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hCA_disj
      · exact hCA_disj.symm
    -- Every x ∈ T₁ has its unique external neighbor in {u₁, u₂}, hence NO neighbor in T₂ ∪ {u₃}!
    have hT1_no_other : ∀ x ∈ T₁, ∀ z : V, z ∉ T₁ → z ≠ u₁ → z ≠ u₂ → ¬ H.Adj x z := by
      intro x hxT1 z hzT1 hzu1 hzu2 hxz
      rcases hcov x hxT1 with h1 | h2
      · have hu1_nT1 : u₁ ∉ T₁ := fun h => (Finset.mem_sdiff.mp (hT1sub h)).2 hu₁W
        exact hzu1 (tri_unique_ext T₁ hT1card hT1cl x hxT1 z u₁ hzT1 hu1_nT1 hxz h1.symm)
      · have hu2_nT1 : u₂ ∉ T₁ := fun h => (Finset.mem_sdiff.mp (hT1sub h)).2 hu₂W
        exact hzu2 (tri_unique_ext T₁ hT1card hT1cl x hxT1 z u₂ hzT1 hu2_nT1 hxz h2.symm)
    -- Count: T₁ = (N(u₁) ∩ T₁) ∪ (N(u₂) ∩ T₁), so one of u₁, u₂ has ≥ 2 neighbors in T₁!
    have hcov_union : T₁ ⊆ (H.neighborFinset u₁ ∩ T₁) ∪ (H.neighborFinset u₂ ∩ T₁) := by
      intro x hx
      rcases hcov x hx with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h1, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h2, hx⟩)
    have hsum_ge3 : 3 ≤ (H.neighborFinset u₁ ∩ T₁).card + (H.neighborFinset u₂ ∩ T₁).card := by
      calc 3 = T₁.card := hT1card.symm
        _ ≤ ((H.neighborFinset u₁ ∩ T₁) ∪ (H.neighborFinset u₂ ∩ T₁)).card := Finset.card_le_card hcov_union
        _ ≤ (H.neighborFinset u₁ ∩ T₁).card + (H.neighborFinset u₂ ∩ T₁).card := Finset.card_union_le _ _
    -- Pick u_hi ∈ {u₁, u₂} with |N(u_hi) ∩ T₁| = 2!
    have hpick : ∃ u_hi ∈ ({u₁, u₂} : Finset V), (H.neighborFinset u_hi ∩ T₁).card = 2 := by
      have h1le : (H.neighborFinset u₁ ∩ T₁).card ≤ 2 :=
        (Finset.card_le_card (Finset.inter_subset_inter_left hT1sub)).trans (hu_le2_U u₁ hu₁_N)
      have h2le : (H.neighborFinset u₂ ∩ T₁).card ≤ 2 :=
        (Finset.card_le_card (Finset.inter_subset_inter_left hT1sub)).trans (hu_le2_U u₂ hu₂_N)
      by_cases h1 : (H.neighborFinset u₁ ∩ T₁).card = 2
      · exact ⟨u₁, by simp, h1⟩
      · exact ⟨u₂, by simp, by omega⟩
    obtain ⟨u_hi, hu_hi_mem, hu_hi_2⟩ := hpick
    have hu_hi_N : u_hi ∈ H.neighborFinset v₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_hi_mem
      rcases hu_hi_mem with rfl | rfl <;> assumption
    have hu_hiW : u_hi ∈ W₀ := Finset.mem_insert_of_mem hu_hi_N
    have hu_hi_ne3 : u_hi ≠ u₃ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_hi_mem
      rcases hu_hi_mem with rfl | rfl
      · exact hu₃_ne1.symm
      · exact hu₃_ne2.symm
    -- All 3 neighbors of u_hi are {v₀} ∪ (N(u_hi) ∩ T₁)!
    have hu_hi_nbhd : H.neighborFinset u_hi = insert v₀ (H.neighborFinset u_hi ∩ T₁) := by
      have hv₀_mem : v₀ ∈ H.neighborFinset u_hi := by
        rw [SimpleGraph.mem_neighborFinset] at hu_hi_N ⊢; exact hu_hi_N.symm
      have hv₀_not : v₀ ∉ H.neighborFinset u_hi ∩ T₁ := fun h =>
        (Finset.mem_sdiff.mp (hT1sub (Finset.mem_inter.mp h).2)).2 (Finset.mem_insert_self v₀ _)
      have hsub : insert v₀ (H.neighborFinset u_hi ∩ T₁) ⊆ H.neighborFinset u_hi :=
        Finset.insert_subset_iff.mpr ⟨hv₀_mem, Finset.inter_subset_left⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_insert_of_notMem hv₀_not, hu_hi_2,
          SimpleGraph.card_neighborFinset_eq_degree, hreg u_hi])).symm
    -- Hence u_hi is NOT adjacent to u₃ and NOT adjacent to any y ∈ T₂!
    have hnu_hi_3 : ¬ H.Adj u_hi u₃ := by
      intro hadj
      have hmem : u₃ ∈ insert v₀ (H.neighborFinset u_hi ∩ T₁) := by
        rw [← hu_hi_nbhd, SimpleGraph.mem_neighborFinset]; exact hadj
      rcases Finset.mem_insert.mp hmem with h30 | h3T1
      · have hu3v := hu₃_N
        rw [h30] at hu3v
        exact H.loopless.irrefl v₀ ((SimpleGraph.mem_neighborFinset _ _ _).mp hu3v)
      · exact (Finset.mem_sdiff.mp (hT1sub (Finset.mem_inter.mp h3T1).2)).2 hu₃W
    have hnu_hi_T2 : ∀ y ∈ T₂, ¬ H.Adj u_hi y := by
      intro y hy hadj
      have hmem : y ∈ insert v₀ (H.neighborFinset u_hi ∩ T₁) := by
        rw [← hu_hi_nbhd, SimpleGraph.mem_neighborFinset]; exact hadj
      rcases Finset.mem_insert.mp hmem with hy0 | hyT1
      · rw [hy0] at hy
        exact (Finset.mem_sdiff.mp (hT2sub hy)).2 (Finset.mem_insert_self v₀ _)
      · exact Finset.disjoint_left.mp hT12disj (Finset.mem_inter.mp hyT1).2 hy
    -- Pick x ∈ T₁ \ (N(u_hi) ∩ T₁) (exists since |T₁| = 3 > 2!)
    have hx_ex : (T₁ \ (H.neighborFinset u_hi ∩ T₁)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : T₁ ⊆ H.neighborFinset u_hi ∩ T₁ := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨x, hx_sdiff⟩ := hx_ex
    have hxT1 : x ∈ T₁ := (Finset.mem_sdiff.mp hx_sdiff).1
    have hnx_uhi : ¬ H.Adj u_hi x := fun hadj =>
      (Finset.mem_sdiff.mp hx_sdiff).2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hxT1⟩)
    -- Pick y ∈ T₂ \ (N(u₃) ∩ T₂) (exists since |N(u₃) ∩ T₂| ≤ |N(u₃) ∩ U₀| ≤ 2 < 3 = |T₂|!)
    have hy_ex : (T₂ \ (H.neighborFinset u₃ ∩ T₂)).Nonempty := by
      have hle2 : (H.neighborFinset u₃ ∩ T₂).card ≤ 2 :=
        (Finset.card_le_card (Finset.inter_subset_inter_left hT2sub)).trans (hu_le2_U u₃ hu₃_N)
      exact Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega)
    obtain ⟨y, hy_sdiff⟩ := hy_ex
    have hyT2 : y ∈ T₂ := (Finset.mem_sdiff.mp hy_sdiff).1
    have hny_u3 : ¬ H.Adj u₃ y := fun hadj =>
      (Finset.mem_sdiff.mp hy_sdiff).2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hyT2⟩)
    have hnx_u3 : ¬ H.Adj u₃ x := fun hadj =>
      hT1_no_other x hxT1 u₃ (fun h => (Finset.mem_sdiff.mp (hT1sub h)).2 hu₃W) hu₃_ne1 hu₃_ne2 hadj.symm
    have hnxy : ¬ H.Adj x y := fun hadj =>
      hT1_no_other x hxT1 y (Finset.disjoint_right.mp hT12disj hyT2)
        (fun h => (Finset.mem_sdiff.mp (hT2sub hyT2)).2 (h ▸ hu₁W))
        (fun h => (Finset.mem_sdiff.mp (hT2sub hyT2)).2 (h ▸ hu₂W)) hadj
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ind4_uwcb u_hi u₃ x y hu_hiW hu₃W hu_hi_ne3 hnu_hi_3 hxT1 hyT2 hnxy
        hnx_uhi hnx_u3 (hnu_hi_T2 y hyT2) hny_u3
    · exact ind4_uwcb u_hi u₃ y x hu_hiW hu₃W hu_hi_ne3 hnu_hi_3 hyT2 hxT1 (fun h => hnxy h.symm)
        (hnu_hi_T2 y hyT2) hny_u3 hnx_uhi hnx_u3
  -- Now Case I: BOTH C_free and A_free are nonempty!
  let C_free := C.filter (fun c => ¬ H.Adj u₁ c ∧ ¬ H.Adj u₂ c)
  let A_free := A.filter (fun b => ¬ H.Adj u₁ b ∧ ¬ H.Adj u₂ b)
  have hC_free_ne : C_free.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine case_covered C A (Or.inl ⟨rfl, rfl⟩) ?_
    intro x hx
    by_contra hnot; push Not at hnot
    have : x ∈ C_free := Finset.mem_filter.mpr ⟨hx, hnot⟩
    rw [hemp] at this; exact Finset.notMem_empty x this
  have hA_free_ne : A_free.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine case_covered A C (Or.inr ⟨rfl, rfl⟩) ?_
    intro x hx
    by_contra hnot; push Not at hnot
    have : x ∈ A_free := Finset.mem_filter.mpr ⟨hx, hnot⟩
    rw [hemp] at this; exact Finset.notMem_empty x this
  -- Every c ∈ C_free must be adjacent to every b ∈ A_free (else {u₁, u₂, c, b} is Ind₄!)
  have hall_adj : ∀ c ∈ C_free, ∀ b ∈ A_free, H.Adj c b := by
    intro c hc b hb
    by_contra hncb
    have hc' := Finset.mem_filter.mp hc
    have hb' := Finset.mem_filter.mp hb
    exact ind4_uwcb u₁ u₂ c b hu₁W hu₂W hu₁₂ hnu₁₂ hc'.1 hb'.1 hncb
      hc'.2.1 hc'.2.2 hb'.2.1 hb'.2.2
  -- Therefore |C_free| = 1 and |A_free| = 1!
  obtain ⟨c₀, hc₀⟩ := hC_free_ne
  obtain ⟨b₀, hb₀⟩ := hA_free_ne
  have hC_free_eq : C_free = {c₀} := by
    ext c
    simp only [Finset.mem_singleton]
    refine ⟨fun hc => ?_, fun h => h ▸ hc₀⟩
    have hcC : c ∈ C := (Finset.mem_filter.mp hc).1
    have hc₀C : c₀ ∈ C := (Finset.mem_filter.mp hc₀).1
    have hb₀A : b₀ ∈ A := (Finset.mem_filter.mp hb₀).1
    exact tri_unique_ext A hAcard hA_clique b₀ hb₀A c c₀
      (Finset.disjoint_left.mp hCA_disj hcC) (Finset.disjoint_left.mp hCA_disj hc₀C)
      (hall_adj c hc b₀ hb₀).symm (hall_adj c₀ hc₀ b₀ hb₀).symm
  have hA_free_eq : A_free = {b₀} := by
    ext b
    simp only [Finset.mem_singleton]
    refine ⟨fun hb => ?_, fun h => h ▸ hb₀⟩
    have hbA : b ∈ A := (Finset.mem_filter.mp hb).1
    have hb₀A : b₀ ∈ A := (Finset.mem_filter.mp hb₀).1
    have hc₀C : c₀ ∈ C := (Finset.mem_filter.mp hc₀).1
    exact tri_unique_ext C hCcard hC_clique c₀ hc₀C b b₀
      (Finset.disjoint_right.mp hCA_disj hbA) (Finset.disjoint_right.mp hCA_disj hb₀A)
      (hall_adj c₀ hc₀ b hb) (hall_adj c₀ hc₀ b₀ hb₀)
  -- Every vertex of U₀ already has its 3rd neighbor in {u₁, u₂, c₀, b₀}, hence NO neighbor is u₃!
  have hu₃_no_U : ∀ z ∈ U₀, ¬ H.Adj u₃ z := by
    intro z hz hadj
    rw [← hCU_union] at hz
    rcases Finset.mem_union.mp hz with hzC | hzA
    · by_cases hzc₀ : z = c₀
      · rw [hzc₀] at hzC hadj
        have hb₀A : b₀ ∈ A := (Finset.mem_filter.mp hb₀).1
        have heq := tri_unique_ext C hCcard hC_clique c₀ hzC u₃ b₀
          (fun h => (Finset.mem_sdiff.mp (hC_sub_U h)).2 hu₃W)
          (Finset.disjoint_right.mp hCA_disj hb₀A)
          hadj.symm (hall_adj c₀ hc₀ b₀ hb₀)
        exact (Finset.mem_sdiff.mp (hA_sub_U hb₀A)).2 (heq ▸ hu₃W)
      · have hnot : z ∉ C_free := by rw [hC_free_eq]; simp [hzc₀]
        have hcov : H.Adj u₁ z ∨ H.Adj u₂ z := by
          by_contra h; push Not at h
          exact hnot (Finset.mem_filter.mpr ⟨hzC, h⟩)
        rcases hcov with h1 | h2
        · have heq := tri_unique_ext C hCcard hC_clique z hzC u₃ u₁
            (fun h => (Finset.mem_sdiff.mp (hC_sub_U h)).2 hu₃W)
            (fun h => (Finset.mem_sdiff.mp (hC_sub_U h)).2 hu₁W)
            hadj.symm h1.symm
          exact hu₃_ne1 heq
        · have heq := tri_unique_ext C hCcard hC_clique z hzC u₃ u₂
            (fun h => (Finset.mem_sdiff.mp (hC_sub_U h)).2 hu₃W)
            (fun h => (Finset.mem_sdiff.mp (hC_sub_U h)).2 hu₂W)
            hadj.symm h2.symm
          exact hu₃_ne2 heq
    · by_cases hzb₀ : z = b₀
      · rw [hzb₀] at hzA hadj
        have hc₀C : c₀ ∈ C := (Finset.mem_filter.mp hc₀).1
        have heq := tri_unique_ext A hAcard hA_clique b₀ hzA u₃ c₀
          (fun h => (Finset.mem_sdiff.mp (hA_sub_U h)).2 hu₃W)
          (Finset.disjoint_left.mp hCA_disj hc₀C)
          hadj.symm (hall_adj c₀ hc₀ b₀ hb₀).symm
        exact (Finset.mem_sdiff.mp (hC_sub_U hc₀C)).2 (heq ▸ hu₃W)
      · have hnot : z ∉ A_free := by rw [hA_free_eq]; simp [hzb₀]
        have hcov : H.Adj u₁ z ∨ H.Adj u₂ z := by
          by_contra h; push Not at h
          exact hnot (Finset.mem_filter.mpr ⟨hzA, h⟩)
        rcases hcov with h1 | h2
        · have heq := tri_unique_ext A hAcard hA_clique z hzA u₃ u₁
            (fun h => (Finset.mem_sdiff.mp (hA_sub_U h)).2 hu₃W)
            (fun h => (Finset.mem_sdiff.mp (hA_sub_U h)).2 hu₁W)
            hadj.symm h1.symm
          exact hu₃_ne1 heq
        · have heq := tri_unique_ext A hAcard hA_clique z hzA u₃ u₂
            (fun h => (Finset.mem_sdiff.mp (hA_sub_U h)).2 hu₃W)
            (fun h => (Finset.mem_sdiff.mp (hA_sub_U h)).2 hu₂W)
            hadj.symm h2.symm
          exact hu₃_ne2 heq
  -- So all 3 neighbors of u₃ lie in W₀ \ {u₃} = {v₀, u₁, u₂}, hence u₃ ~ u₁ AND u₃ ~ u₂!
  -- That means u₁ has ≥ 2 neighbors in W₀ ({v₀, u₃}) so ≤ 1 in U₀, and u₂ has ≤ 1 in U₀,
  -- total ≤ 2 vertices of U₀ covered by {u₁, u₂}, contradicting 4 vertices covered!
  have hu₃_sub : H.neighborFinset u₃ ⊆ W₀.erase u₃ := by
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro h; subst h; exact H.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    · by_contra hwW
      exact hu₃_no_U w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwW⟩)
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
  have hu₃_eq_W : H.neighborFinset u₃ = W₀.erase u₃ := by
    apply Finset.eq_of_subset_of_card_le hu₃_sub
    rw [Finset.card_erase_of_mem hu₃W, hW₀card, SimpleGraph.card_neighborFinset_eq_degree, hreg u₃]
  have hu₃_adj1 : H.Adj u₃ u₁ := by
    have : u₁ ∈ H.neighborFinset u₃ := by rw [hu₃_eq_W]; exact Finset.mem_erase.mpr ⟨hu₃_ne1.symm, hu₁W⟩
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp this
  have hu₃_adj2 : H.Adj u₃ u₂ := by
    have : u₂ ∈ H.neighborFinset u₃ := by rw [hu₃_eq_W]; exact Finset.mem_erase.mpr ⟨hu₃_ne2.symm, hu₂W⟩
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp this
  have hu1_le1 : (H.neighborFinset u₁ ∩ U₀).card ≤ 1 := by
    have hv₀_mem : v₀ ∈ H.neighborFinset u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₁_N).symm
    have hu₃_m : u₃ ∈ H.neighborFinset u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mpr hu₃_adj1.symm
    have hne : v₀ ≠ u₃ := by
      intro h; rw [← h] at hu₃_N
      exact H.loopless.irrefl v₀ ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₃_N)
    have hdisj : Disjoint ({v₀, u₃} : Finset V) (H.neighborFinset u₁ ∩ U₀) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hzU := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with hz1 | hz1
      · rw [hz1] at hzU; exact hzU (Finset.mem_insert_self v₀ _)
      · rw [hz1] at hzU; exact hzU hu₃W
    have hsub : {v₀, u₃} ∪ (H.neighborFinset u₁ ∩ U₀) ⊆ H.neighborFinset u₁ := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl <;> assumption
      · exact (Finset.mem_inter.mp hz2).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne,
      SimpleGraph.card_neighborFinset_eq_degree, hreg u₁] at hc
    omega
  have hu2_le1 : (H.neighborFinset u₂ ∩ U₀).card ≤ 1 := by
    have hv₀_mem : v₀ ∈ H.neighborFinset u₂ := (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₂_N).symm
    have hu₃_m : u₃ ∈ H.neighborFinset u₂ := (SimpleGraph.mem_neighborFinset _ _ _).mpr hu₃_adj2.symm
    have hne : v₀ ≠ u₃ := by
      intro h; rw [← h] at hu₃_N
      exact H.loopless.irrefl v₀ ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₃_N)
    have hdisj : Disjoint ({v₀, u₃} : Finset V) (H.neighborFinset u₂ ∩ U₀) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hzU := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with hz1 | hz1
      · rw [hz1] at hzU; exact hzU (Finset.mem_insert_self v₀ _)
      · rw [hz1] at hzU; exact hzU hu₃W
    have hsub : {v₀, u₃} ∪ (H.neighborFinset u₂ ∩ U₀) ⊆ H.neighborFinset u₂ := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl <;> assumption
      · exact (Finset.mem_inter.mp hz2).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne,
      SimpleGraph.card_neighborFinset_eq_degree, hreg u₂] at hc
    omega
  -- But U₀ \ {c₀, b₀} (size 4) ⊆ (N(u₁) ∩ U₀) ∪ (N(u₂) ∩ U₀) (size ≤ 2)!
  have hcov4 : U₀ \ {c₀, b₀} ⊆ (H.neighborFinset u₁ ∩ U₀) ∪ (H.neighborFinset u₂ ∩ U₀) := by
    intro z hz
    have hzU := (Finset.mem_sdiff.mp hz).1
    have hne : z ≠ c₀ ∧ z ≠ b₀ := by
      have := (Finset.mem_sdiff.mp hz).2; simp at this; exact this
    have hcov : H.Adj u₁ z ∨ H.Adj u₂ z := by
      rw [← hCU_union] at hzU
      by_contra h; push Not at h
      rcases Finset.mem_union.mp hzU with hzC | hzA
      · have : z ∈ C_free := Finset.mem_filter.mpr ⟨hzC, h⟩
        rw [hC_free_eq] at this; exact hne.1 (Finset.mem_singleton.mp this)
      · have : z ∈ A_free := Finset.mem_filter.mpr ⟨hzA, h⟩
        rw [hA_free_eq] at this; exact hne.2 (Finset.mem_singleton.mp this)
    rcases hcov with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h1, hzU⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h2, hzU⟩)
  have hsub_cb : ({c₀, b₀} : Finset V) ⊆ U₀ := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hC_sub_U (Finset.mem_filter.mp hc₀).1
    · exact hA_sub_U (Finset.mem_filter.mp hb₀).1
  have hne_cb : c₀ ≠ b₀ := fun h =>
    Finset.disjoint_left.mp hCA_disj (Finset.mem_filter.mp hc₀).1 (h ▸ (Finset.mem_filter.mp hb₀).1)
  have h4le2 : (U₀ \ {c₀, b₀}).card ≤ (H.neighborFinset u₁ ∩ U₀).card + (H.neighborFinset u₂ ∩ U₀).card :=
    (Finset.card_le_card hcov4).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset hsub_cb, hU₀card, Finset.card_pair hne_cb] at h4le2
  omega

-- Connectedness helpers for small bags in G
private lemma connected_singleton (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected :=
  { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
      subst this; exact SimpleGraph.Reachable.refl _
    nonempty := ⟨⟨x, rfl⟩⟩ }

private lemma connected_pair (G : SimpleGraph V) {x y : V} (h : G.Adj x y) :
    (G.induce ({x, y} : Set V)).Connected :=
  { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h
      · exact SimpleGraph.Adj.reachable h.symm
      · exact SimpleGraph.Reachable.refl _
    nonempty := ⟨⟨x, by simp⟩⟩ }

private lemma connected_triple_of_compl_le_one (G : SimpleGraph V) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : G.Adj a b ∨ G.Adj a c) (h2 : G.Adj b a ∨ G.Adj b c) (h3 : G.Adj c a ∨ G.Adj c b) :
    (G.induce ({a, b, c} : Set V)).Connected := by
  let va : ({a, b, c} : Set V) := ⟨a, by simp⟩
  let vb : ({a, b, c} : Set V) := ⟨b, by simp⟩
  let vc : ({a, b, c} : Set V) := ⟨c, by simp⟩
  have hrb : (G.induce ({a, b, c} : Set V)).Reachable va vb := by
    rcases h1 with h | h
    · exact SimpleGraph.Adj.reachable h
    · rcases h2 with h' | h'
      · exact SimpleGraph.Adj.reachable h'.symm
      · exact (SimpleGraph.Adj.reachable (G := G.induce ({a, b, c} : Set V)) (u := va) (v := vc) h).trans
          (SimpleGraph.Adj.reachable (G := G.induce ({a, b, c} : Set V)) (u := vc) (v := vb) h'.symm)
  have hrc : (G.induce ({a, b, c} : Set V)).Reachable va vc := by
    rcases h1 with h | h
    · rcases h3 with h' | h'
      · exact SimpleGraph.Adj.reachable h'.symm
      · exact (SimpleGraph.Adj.reachable (G := G.induce ({a, b, c} : Set V)) (u := va) (v := vb) h).trans
          (SimpleGraph.Adj.reachable (G := G.induce ({a, b, c} : Set V)) (u := vb) (v := vc) h'.symm)
    · exact SimpleGraph.Adj.reachable h
  have hr_all : ∀ x : ({a, b, c} : Set V), (G.induce ({a, b, c} : Set V)).Reachable va x := by
    intro ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hrb
    · exact hrc
  exact { preconnected := fun x y => (hr_all x).symm.trans (hr_all y), nonempty := ⟨va⟩ }

-- Part 3: K₄ in H = Gᶜ implies HasK6Minor G!
private lemma k6_of_k4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hdeg : ∀ v : V, Gᶜ.degree v ≤ 3)
    (C : Finset V) (hCcard : C.card = 4)
    (hCcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Gᶜ.Adj x y) :
    OMA.S_opg_jorgensens_conjecture.HasK6Minor G := by
  let R := Finset.univ \ C
  have hRcard : R.card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hcard, hCcard]
  -- Every v ∈ C is adjacent in G to EVERY r ∈ R!
  have hCR_adj : ∀ v ∈ C, ∀ r ∈ R, G.Adj v r := by
    intro v hv r hr
    have hr_notC : r ∉ C := (Finset.mem_sdiff.mp hr).2
    have hvr : v ≠ r := fun h => hr_notC (h ▸ hv)
    by_contra hnadj
    have hsub : insert r (C.erase v) ⊆ Gᶜ.neighborFinset v := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ⟨hvr, hnadj⟩
      · exact hCcl v hv z (Finset.mem_of_mem_erase hz') (Finset.ne_of_mem_erase hz').symm
    have hr_not : r ∉ C.erase v := fun h => hr_notC (Finset.mem_of_mem_erase h)
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hr_not, Finset.card_erase_of_mem hv, hCcard,
      SimpleGraph.card_neighborFinset_eq_degree] at h4
    have := hdeg v; omega
  -- Pick w₀ ∈ R and w₁ ∈ R \ {w₀} with G.Adj w₀ w₁!
  obtain ⟨w₀, hw₀R⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  have hex_w1 : (R \ insert w₀ (Gᶜ.neighborFinset w₀)).Nonempty := by
    have hle : (Gᶜ.neighborFinset w₀ ∩ R).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg w₀)
    have h1 : R \ insert w₀ (Gᶜ.neighborFinset w₀) = R \ insert w₀ (Gᶜ.neighborFinset w₀ ∩ R) := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter]; tauto
    rw [h1]
    have hw₀_not : w₀ ∉ Gᶜ.neighborFinset w₀ ∩ R := by simp [SimpleGraph.mem_neighborFinset]
    have hsub : insert w₀ (Gᶜ.neighborFinset w₀ ∩ R) ⊆ R :=
      Finset.insert_subset_iff.mpr ⟨hw₀R, Finset.inter_subset_right⟩
    exact Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hw₀_not]; omega)
  obtain ⟨w₁, hw₁_mem⟩ := hex_w1
  have hw₁R : w₁ ∈ R := (Finset.mem_sdiff.mp hw₁_mem).1
  have hw₀₁ : w₀ ≠ w₁ := fun h => (Finset.mem_sdiff.mp hw₁_mem).2 (by simp [h])
  have hw₀₁_adj : G.Adj w₀ w₁ := by
    have hnot := (Finset.mem_sdiff.mp hw₁_mem).2
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
      not_or, not_and, not_not] at hnot
    exact hnot.2 hw₀₁
  let R' := R \ {w₀, w₁}
  have hR'card : R'.card = 4 := by
    have hsub : ({w₀, w₁} : Finset V) ⊆ R := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, hRcard, Finset.card_pair hw₀₁]
  -- Biject C with Fin 4 and R' with Fin 4!
  let eC : Fin 4 ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCcard])).symm
  let eR : Fin 4 ≃ R' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR'card])).symm
  let B : Fin 6 → Set V := fun i =>
    if h : i.val < 4 then {(eC ⟨i.val, h⟩).1, (eR ⟨i.val, h⟩).1}
    else if i.val = 4 then {w₀}
    else {w₁}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [B]
    split_ifs <;> simp
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    dsimp only [B] at hxi hxj
    have hC_disj_R : ∀ a ∈ C, ∀ b ∈ R, a ≠ b := fun a ha b hb hab =>
      (Finset.mem_sdiff.mp hb).2 (hab ▸ ha)
    have hR'_sub_R : ∀ b ∈ R', b ∈ R := fun b hb => (Finset.mem_sdiff.mp hb).1
    have hR'_ne_w : ∀ b ∈ R', b ≠ w₀ ∧ b ≠ w₁ := fun b hb => by
      have := (Finset.mem_sdiff.mp hb).2; simp at this; exact this
    split_ifs at hxi hxj with hi hj hj' hi4 hj4 hj4'
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with h | h
      · exact hij (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (eC.injective (Subtype.ext h))))
      · exact hC_disj_R _ (eC _).2 _ (hR'_sub_R _ (eR _).2) h
      · exact hC_disj_R _ (eC _).2 _ (hR'_sub_R _ (eR _).2) h.symm
      · exact hij (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (eR.injective (Subtype.ext h))))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
      rcases hxi with rfl | rfl
      · exact hC_disj_R _ (eC _).2 w₀ hw₀R hxj
      · exact (hR'_ne_w _ (eR _).2).1 hxj
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
      rcases hxi with rfl | rfl
      · exact hC_disj_R _ (eC _).2 w₁ hw₁R hxj
      · exact (hR'_ne_w _ (eR _).2).2 hxj
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
      rcases hxj with h | h
      · exact hC_disj_R _ (eC _).2 w₀ hw₀R (hxi.symm.trans h).symm
      · exact (hR'_ne_w _ (eR _).2).1 (hxi.symm.trans h).symm
    · exact hij (Fin.ext (by omega))
    · simp only [Set.mem_singleton_iff] at hxi hxj
      exact hw₀₁ (hxi.symm.trans hxj)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
      rcases hxj with h | h
      · exact hC_disj_R _ (eC _).2 w₁ hw₁R (hxi.symm.trans h).symm
      · exact (hR'_ne_w _ (eR _).2).2 (hxi.symm.trans h).symm
    · simp only [Set.mem_singleton_iff] at hxi hxj
      exact hw₀₁ (hxj.symm.trans hxi)
    · exact hij (Fin.ext (by omega))
  · intro i
    dsimp only [B]
    by_cases hi : i.val < 4
    · rw [dif_pos hi]
      exact connected_pair G (hCR_adj _ (eC ⟨i.val, hi⟩).2 _ (Finset.mem_sdiff.mp (eR ⟨i.val, hi⟩).2).1)
    · rw [dif_neg hi]
      by_cases hi4 : i.val = 4
      · rw [if_pos hi4]; exact connected_singleton G w₀
      · rw [if_neg hi4]; exact connected_singleton G w₁
  · intro i j hij
    dsimp only [B]
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · rw [dif_pos hi, dif_pos hj]
      exact ⟨(eC ⟨i.val, hi⟩).1, by simp, (eR ⟨j.val, hj⟩).1, by simp,
        hCR_adj _ (eC _).2 _ (Finset.mem_sdiff.mp (eR _).2).1⟩
    · rw [dif_pos hi, dif_neg hj]
      by_cases hj4 : j.val = 4
      · rw [if_pos hj4]; exact ⟨(eC ⟨i.val, hi⟩).1, by simp, w₀, by simp, hCR_adj _ (eC _).2 w₀ hw₀R⟩
      · rw [if_neg hj4]; exact ⟨(eC ⟨i.val, hi⟩).1, by simp, w₁, by simp, hCR_adj _ (eC _).2 w₁ hw₁R⟩
    · rw [dif_neg hi, dif_pos hj]
      by_cases hi4 : i.val = 4
      · rw [if_pos hi4]; exact ⟨w₀, by simp, (eC ⟨j.val, hj⟩).1, by simp, (hCR_adj _ (eC _).2 w₀ hw₀R).symm⟩
      · rw [if_neg hi4]; exact ⟨w₁, by simp, (eC ⟨j.val, hj⟩).1, by simp, (hCR_adj _ (eC _).2 w₁ hw₁R).symm⟩
    · rw [dif_neg hi, dif_neg hj]
      by_cases hi4 : i.val = 4 <;> by_cases hj4 : j.val = 4
      · exact absurd (Fin.ext (by omega)) hij
      · rw [if_pos hi4, if_neg hj4]; exact ⟨w₀, by simp, w₁, by simp, hw₀₁_adj⟩
      · rw [if_neg hi4, if_pos hj4]; exact ⟨w₁, by simp, w₀, by simp, hw₀₁_adj.symm⟩
      · exact absurd (Fin.ext (by omega)) hij

-- Helper: build HasK6Minor from Ind₄ I and two disjoint connected bags B₄, B₅ ⊆ R = univ \ I!
private lemma k6_of_ind4_and_bags (G : SimpleGraph V)
    (I : Finset V) (hIcard : I.card = 4)
    (hIind : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → G.Adj x y)
    (B₄ B₅ : Set V)
    (hB₄ne : B₄.Nonempty) (hB₅ne : B₅.Nonempty)
    (hB₄sub : ∀ x ∈ B₄, x ∉ I) (hB₅sub : ∀ x ∈ B₅, x ∉ I)
    (hB45disj : Disjoint B₄ B₅)
    (hB₄conn : (G.induce B₄).Connected) (hB₅conn : (G.induce B₅).Connected)
    (hB45adj : ∃ a ∈ B₄, ∃ b ∈ B₅, G.Adj a b)
    (hI4adj : ∀ x ∈ I, ∃ a ∈ B₄, G.Adj x a)
    (hI5adj : ∀ x ∈ I, ∃ b ∈ B₅, G.Adj x b) :
    OMA.S_opg_jorgensens_conjecture.HasK6Minor G := by
  let eI : Fin 4 ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIcard])).symm
  let B : Fin 6 → Set V := fun i =>
    if h : i.val < 4 then {(eI ⟨i.val, h⟩).1}
    else if i.val = 4 then B₄
    else B₅
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [B]; split_ifs
    · simp
    · exact hB₄ne
    · exact hB₅ne
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    dsimp only [B] at hxi hxj
    split_ifs at hxi hxj with hi hj hj' hi4 hj4 hj4'
    · simp only [Set.mem_singleton_iff] at hxi hxj
      exact hij (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (eI.injective (Subtype.ext (hxi.symm.trans hxj)))))
    · simp only [Set.mem_singleton_iff] at hxi
      exact hB₄sub x hxj (hxi ▸ (eI _).2)
    · simp only [Set.mem_singleton_iff] at hxi
      exact hB₅sub x hxj (hxi ▸ (eI _).2)
    · simp only [Set.mem_singleton_iff] at hxj
      exact hB₄sub x hxi (hxj ▸ (eI _).2)
    · exact hij (Fin.ext (by omega))
    · exact Set.disjoint_left.mp hB45disj hxi hxj
    · simp only [Set.mem_singleton_iff] at hxj
      exact hB₅sub x hxi (hxj ▸ (eI _).2)
    · exact Set.disjoint_left.mp hB45disj hxj hxi
    · exact hij (Fin.ext (by omega))
  · intro i; dsimp only [B]
    by_cases hi : i.val < 4
    · rw [dif_pos hi]; exact connected_singleton G _
    · rw [dif_neg hi]
      by_cases hi4 : i.val = 4
      · rw [if_pos hi4]; exact hB₄conn
      · rw [if_neg hi4]; exact hB₅conn
  · intro i j hij
    dsimp only [B]
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · rw [dif_pos hi, dif_pos hj]
      refine ⟨(eI ⟨i.val, hi⟩).1, rfl, (eI ⟨j.val, hj⟩).1, rfl,
        hIind _ (eI _).2 _ (eI _).2 ?_⟩
      intro heq
      exact hij (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (eI.injective (Subtype.ext heq))))
    · rw [dif_pos hi, dif_neg hj]
      by_cases hj4 : j.val = 4
      · rw [if_pos hj4]; obtain ⟨a, ha, hadj⟩ := hI4adj (eI ⟨i.val, hi⟩).1 (eI _).2; exact ⟨_, rfl, a, ha, hadj⟩
      · rw [if_neg hj4]; obtain ⟨b, hb, hadj⟩ := hI5adj (eI ⟨i.val, hi⟩).1 (eI _).2; exact ⟨_, rfl, b, hb, hadj⟩
    · rw [dif_neg hi, dif_pos hj]
      by_cases hi4 : i.val = 4
      · rw [if_pos hi4]; obtain ⟨a, ha, hadj⟩ := hI4adj (eI ⟨j.val, hj⟩).1 (eI _).2; exact ⟨a, ha, _, rfl, hadj.symm⟩
      · rw [if_neg hi4]; obtain ⟨b, hb, hadj⟩ := hI5adj (eI ⟨j.val, hj⟩).1 (eI _).2; exact ⟨b, hb, _, rfl, hadj.symm⟩
    · rw [dif_neg hi, dif_neg hj]
      by_cases hi4 : i.val = 4 <;> by_cases hj4 : j.val = 4
      · exact absurd (Fin.ext (by omega)) hij
      · rw [if_pos hi4, if_neg hj4]; exact hB45adj
      · rw [if_neg hi4, if_pos hj4]; obtain ⟨a, ha, b, hb, hadj⟩ := hB45adj; exact ⟨b, hb, a, ha, hadj.symm⟩
      · exact absurd (Fin.ext (by omega)) hij

-- Helper: a 3-element subset S ⊆ R has connected G[S] if no vertex in S is H-adj to both others!
private lemma connected_of_no_cherry (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hScard : S.card = 3)
    (hno : ∀ u ∈ S, (Gᶜ.neighborFinset u ∩ S).card ≤ 1) :
    (G.induce (S : Set V)).Connected := by
  obtain ⟨a, b, c, hab, hac, hbc, hSeq⟩ := Finset.card_eq_three.mp hScard
  have hcast : (S : Set V) = ({a, b, c} : Set V) := by rw [hSeq]; simp
  rw [hcast]
  have aux : ∀ x y z : V, ({x, y, z} : Finset V) = S → x ≠ y → x ≠ z → y ≠ z →
      G.Adj x y ∨ G.Adj x z := by
    intro x y z heq hxy hxz hyz
    by_contra hnot; push Not at hnot
    have hxS : x ∈ S := by rw [← heq]; simp
    have hsub : ({y, z} : Finset V) ⊆ Gᶜ.neighborFinset x ∩ S := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_inter.mpr ⟨?_, by rw [← heq]; simp [hw]⟩
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
      rcases hw with rfl | rfl
      · exact ⟨hxy, hnot.1⟩
      · exact ⟨hxz, hnot.2⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hyz] at h2
    have := hno x hxS
    omega
  refine connected_triple_of_compl_le_one G hab hac hbc
    (aux a b c hSeq.symm hab hac hbc)
    (aux b a c (by rw [hSeq]; ext w; simp; tauto) hab.symm hbc hac)
    (aux c a b (by rw [hSeq]; ext w; simp; tauto) hac.symm hbc.symm hab)

-- Part 4: Ind₄ in H = Gᶜ implies HasK6Minor G!
set_option maxHeartbeats 800000 in
private lemma k6_of_ind4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hdeg : ∀ v : V, Gᶜ.degree v ≤ 3)
    (I : Finset V) (hIcard : I.card = 4)
    (hIcl : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ Gᶜ.Adj x y) :
    OMA.S_opg_jorgensens_conjecture.HasK6Minor G := by
  let H := Gᶜ
  have hHdeg : ∀ v : V, H.degree v ≤ 3 := hdeg
  let R := Finset.univ \ I
  have hRcard : R.card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcard, hIcard]
  have hIadjG : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    have hn := hIcl x hx y hy hxy
    simp only [SimpleGraph.compl_adj, not_and, not_not] at hn
    exact hn hxy
  -- If u ∈ R has deg_R(u) = 3, then u is adjacent in G to EVERY x ∈ I!
  have deg3_adj_I : ∀ u ∈ R, (H.neighborFinset u ∩ R).card = 3 → ∀ x ∈ I, G.Adj x u := by
    intro u huR h3 x hxI
    have hxu : x ≠ u := fun h => (Finset.mem_sdiff.mp huR).2 (h ▸ hxI)
    by_contra hnadj
    have hx_mem : x ∈ H.neighborFinset u := by
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
      exact ⟨hxu.symm, fun h => hnadj h.symm⟩
    have hx_notR : x ∉ H.neighborFinset u ∩ R := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hxI
    have hsub : insert x (H.neighborFinset u ∩ R) ⊆ H.neighborFinset u :=
      Finset.insert_subset_iff.mpr ⟨hx_mem, Finset.inter_subset_left⟩
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx_notR, h3, SimpleGraph.card_neighborFinset_eq_degree] at h4
    have := hHdeg u; omega
  let D3 := R.filter (fun u => (H.neighborFinset u ∩ R).card = 3)
  -- Rule 1: two non-adjacent vertices in D3 give a K₆ in G!
  by_cases hrule1 : ∃ a ∈ D3, ∃ b ∈ D3, a ≠ b ∧ ¬ H.Adj a b
  · obtain ⟨a, haD, b, hbD, hab, hnab⟩ := hrule1
    have ha := Finset.mem_filter.mp haD
    have hb := Finset.mem_filter.mp hbD
    have habG : G.Adj a b := by
      simp only [H, SimpleGraph.compl_adj, not_and, not_not] at hnab; exact hnab hab
    refine k6_of_ind4_and_bags G I hIcard hIadjG {a} {b} (by simp) (by simp)
      (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact (Finset.mem_sdiff.mp ha.1).2)
      (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact (Finset.mem_sdiff.mp hb.1).2)
      (Set.disjoint_singleton.mpr hab)
      (connected_singleton G a) (connected_singleton G b)
      ⟨a, rfl, b, rfl, habG⟩
      (fun x hx => ⟨a, rfl, deg3_adj_I a ha.1 ha.2 x hx⟩)
      (fun x hx => ⟨b, rfl, deg3_adj_I b hb.1 hb.2 x hx⟩)
  push Not at hrule1
  -- Helper: from a 3+3 split R = B₁ ⊔ B₂ with no cherries in B₁ or B₂ and no I-blocker, get HasK6Minor!
  have build_33 : ∀ B₁ : Finset V, B₁ ⊆ R → B₁.card = 3 →
      (∀ u ∈ B₁, (H.neighborFinset u ∩ B₁).card ≤ 1) →
      (∀ u ∈ R \ B₁, (H.neighborFinset u ∩ (R \ B₁)).card ≤ 1) →
      (∀ x ∈ I, ∃ a ∈ B₁, G.Adj x a) →
      (∀ x ∈ I, ∃ b ∈ R \ B₁, G.Adj x b) →
      OMA.S_opg_jorgensens_conjecture.HasK6Minor G := by
    intro B₁ hB₁sub hB₁card hch1 hch2 hI1 hI2
    let B₂ := R \ B₁
    have hB₂card : B₂.card = 3 := by rw [Finset.card_sdiff_of_subset hB₁sub, hRcard, hB₁card]
    have hB₁ne : (B₁ : Set V).Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
    have hB₂ne : (B₂ : Set V).Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
    have hdisj : Disjoint (B₁ : Set V) (B₂ : Set V) :=
      Finset.disjoint_coe.mpr Finset.disjoint_sdiff
    have hB12adj : ∃ a ∈ (B₁ : Set V), ∃ b ∈ (B₂ : Set V), G.Adj a b := by
      by_contra hall
      push Not at hall
      -- If NO G-edge between B₁ and B₂, every a ∈ B₁ is H-adj to all 3 vertices of B₂,
      -- so every a ∈ B₁ has deg_R = 3 and ZERO edges inside B₁ -> 3 non-adjacent vertices in D3,
      -- contradicting hrule1!
      obtain ⟨a₁, a₂, a₃, ha12, _, _, hB₁eq⟩ := Finset.card_eq_three.mp hB₁card
      have ha_D3 : ∀ a ∈ B₁, a ∈ D3 ∧ ∀ a' ∈ B₁, a' ≠ a → ¬ H.Adj a a' := by
        intro a ha
        have hsub : B₂ ⊆ H.neighborFinset a ∩ R := by
          intro b hb
          refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_sdiff.mp hb).1⟩
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
          exact ⟨fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ ha), hall a ha b hb⟩
        have h3 : (H.neighborFinset a ∩ R).card = 3 := by
          have hge := Finset.card_le_card hsub
          rw [hB₂card] at hge
          have hle : (H.neighborFinset a ∩ R).card ≤ 3 :=
            (Finset.card_le_card Finset.inter_subset_left).trans
              (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hHdeg a)
          omega
        have heq : H.neighborFinset a ∩ R = B₂ :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [h3, hB₂card])).symm
        refine ⟨Finset.mem_filter.mpr ⟨hB₁sub ha, h3⟩, ?_⟩
        intro a' ha' _ hadj
        have hmem : a' ∈ B₂ := by
          rw [← heq]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hB₁sub ha'⟩
        exact (Finset.mem_sdiff.mp hmem).2 ha'
      have ha1 : a₁ ∈ B₁ := by rw [hB₁eq]; simp
      have ha2 : a₂ ∈ B₁ := by rw [hB₁eq]; simp
      exact (ha_D3 a₁ ha1).2 a₂ ha2 ha12.symm (hrule1 a₁ (ha_D3 a₁ ha1).1 a₂ (ha_D3 a₂ ha2).1 ha12)
    exact k6_of_ind4_and_bags G I hIcard hIadjG (B₁ : Set V) (B₂ : Set V) hB₁ne hB₂ne
      (fun x hx => (Finset.mem_sdiff.mp (hB₁sub hx)).2)
      (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2)
      hdisj (connected_of_no_cherry G B₁ hB₁card hch1) (connected_of_no_cherry G B₂ hB₂card hch2)
      hB12adj hI1 hI2
  -- Case 4b: D3.card ≥ 2!
  by_cases hD3ge2 : 2 ≤ D3.card
  · obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq hD3ge2
    obtain ⟨a, b, hab, hS2eq⟩ := Finset.card_eq_two.mp hS2card
    have haD : a ∈ D3 := hS2sub (by rw [hS2eq]; simp)
    have hbD : b ∈ D3 := hS2sub (by rw [hS2eq]; simp)
    have haR : a ∈ R := (Finset.mem_filter.mp haD).1
    have hbR : b ∈ R := (Finset.mem_filter.mp hbD).1
    have ha3 : (H.neighborFinset a ∩ R).card = 3 := (Finset.mem_filter.mp haD).2
    have hb3 : (H.neighborFinset b ∩ R).card = 3 := (Finset.mem_filter.mp hbD).2
    have habH : H.Adj a b := hrule1 a haD b hbD hab
    let Q := R \ {a, b}
    have hQcard : Q.card = 4 := by
      have hsub : ({a, b} : Finset V) ⊆ R := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, hRcard, Finset.card_pair hab]
    -- Helper: if Q₁ ⊆ Q, Q₁.card = 2, and (a, Q₁) and (b, Q \ Q₁) have no cherries, we win!
    have finish_Q1 : ∀ Q₁ : Finset V, Q₁ ⊆ Q → Q₁.card = 2 →
        (∀ u ∈ insert a Q₁, (H.neighborFinset u ∩ insert a Q₁).card ≤ 1) →
        (∀ u ∈ insert b (Q \ Q₁), (H.neighborFinset u ∩ insert b (Q \ Q₁)).card ≤ 1) →
        OMA.S_opg_jorgensens_conjecture.HasK6Minor G := by
      intro Q₁ hQ₁sub hQ₁card hch1 hch2
      let B₁ := insert a Q₁
      have ha_notQ : a ∉ Q := by simp [Q]
      have hb_notQ : b ∉ Q := by simp [Q]
      have hB₁sub : B₁ ⊆ R := Finset.insert_subset_iff.mpr ⟨haR, hQ₁sub.trans Finset.sdiff_subset⟩
      have hB₁card : B₁.card = 3 := by
        rw [Finset.card_insert_of_notMem (fun h => ha_notQ (hQ₁sub h)), hQ₁card]
      have hB₂eq : R \ B₁ = insert b (Q \ Q₁) := by
        ext z
        simp only [B₁, Q, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hzR, hnot⟩
          push Not at hnot
          by_cases hzb : z = b
          · exact Or.inl hzb
          · exact Or.inr ⟨⟨hzR, by simp [hnot.1, hzb]⟩, hnot.2⟩
        · intro hz
          rcases hz with rfl | ⟨⟨hzR, hnotab⟩, hnotQ1⟩
          · exact ⟨hbR, by
              simp only [not_or]
              exact ⟨hab.symm, fun h => hb_notQ (hQ₁sub h)⟩⟩
          · simp only [not_or] at hnotab
            exact ⟨hzR, by simp [hnotab.1, hnotQ1]⟩
      refine build_33 B₁ hB₁sub hB₁card hch1 (hB₂eq ▸ hch2) ?_ ?_
      · intro x hx; exact ⟨a, Finset.mem_insert_self a Q₁, deg3_adj_I a haR ha3 x hx⟩
      · intro x hx
        exact ⟨b, by rw [hB₂eq]; exact Finset.mem_insert_self b _, deg3_adj_I b hbR hb3 x hx⟩
    -- Helper to check no-cherry on {p, x, y} directly!
    have no_cherry_3 : ∀ p x y : V, p ≠ x → p ≠ y → x ≠ y →
        ¬ (H.Adj p x ∧ H.Adj p y) → ¬ (H.Adj x p ∧ H.Adj x y) → ¬ (H.Adj y p ∧ H.Adj y x) →
        ∀ u ∈ ({p, x, y} : Finset V), (H.neighborFinset u ∩ {p, x, y}).card ≤ 1 := by
      intro p x y hpx hpy hxy h1 h2 h3 u hu
      have check : ∀ w r s : V, w ≠ r → w ≠ s → r ≠ s → ¬ (H.Adj w r ∧ H.Adj w s) →
          (H.neighborFinset w ∩ {w, r, s}).card ≤ 1 := by
        intro w r s _ _ _ hnot
        have hsub : H.neighborFinset w ∩ {w, r, s} ⊆
            if H.Adj w r then {r} else {s} := by
          intro z hz
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hz).1
          have hmem := (Finset.mem_inter.mp hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hz_eq | hz_eq | hz_eq
          · rw [hz_eq] at hadj; exact absurd hadj (H.loopless.irrefl w)
          · rw [hz_eq] at hadj ⊢; simp [hadj]
          · rw [hz_eq] at hadj ⊢
            split_ifs with hr
            · exact absurd ⟨hr, hadj⟩ hnot
            · simp
        exact (Finset.card_le_card hsub).trans (by split_ifs <;> simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu_eq | hu_eq | hu_eq
      · rw [hu_eq]; exact check p x y hpx hpy hxy h1
      · rw [hu_eq]; have heq : ({p, x, y} : Finset V) = {x, p, y} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [heq]; exact check x p y hpx.symm hxy hpy h2
      · rw [hu_eq]; have heq : ({p, x, y} : Finset V) = {y, p, x} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [heq]; exact check y p x hpy.symm hxy.symm hpx h3
    -- Analyze Na = N_R(a) \ {b} (size 2) and Nb = N_R(b) \ {a} (size 2) inside Q (size 4)!
    let Na := (H.neighborFinset a ∩ R).erase b
    let Nb := (H.neighborFinset b ∩ R).erase a
    have hNa_sub_Q : Na ⊆ Q := by
      intro z hz
      have hne_b := Finset.ne_of_mem_erase hz
      have hmem := Finset.mem_of_mem_erase hz
      have hne_a : z ≠ a := by
        intro h; subst h
        exact H.loopless.irrefl z ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hmem).1)
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hmem).2, by simp [hne_a, hne_b]⟩
    have hNb_sub_Q : Nb ⊆ Q := by
      intro z hz
      have hne_a := Finset.ne_of_mem_erase hz
      have hmem := Finset.mem_of_mem_erase hz
      have hne_b : z ≠ b := by
        intro h; subst h
        exact H.loopless.irrefl z ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hmem).1)
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hmem).2, by simp [hne_a, hne_b]⟩
    have hNacard : Na.card = 2 := by
      have hb_mem : b ∈ H.neighborFinset a ∩ R :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr habH, hbR⟩
      rw [Finset.card_erase_of_mem hb_mem, ha3]
    have hNbcard : Nb.card = 2 := by
      have ha_mem : a ∈ H.neighborFinset b ∩ R :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr habH.symm, haR⟩
      rw [Finset.card_erase_of_mem ha_mem, hb3]
    have hNa_iff : ∀ z ∈ Q, H.Adj a z ↔ z ∈ Na := by
      intro z hz
      have hzR := (Finset.mem_sdiff.mp hz).1
      have hzb : z ≠ b := by have := (Finset.mem_sdiff.mp hz).2; simp at this; exact this.2
      simp [Na, SimpleGraph.mem_neighborFinset, hzR, hzb]
    have hNb_iff : ∀ z ∈ Q, H.Adj b z ↔ z ∈ Nb := by
      intro z hz
      have hzR := (Finset.mem_sdiff.mp hz).1
      have hza : z ≠ a := by have := (Finset.mem_sdiff.mp hz).2; simp at this; exact this.1
      simp [Nb, SimpleGraph.mem_neighborFinset, hzR, hza]
    -- Helper: given a partition Q = {p₁, p₂, q₁, q₂} of 4 distinct vertices, apply finish_Q1 to Q₁ = {p₁, p₂}!
    have try_pair : ∀ p₁ p₂ q₁ q₂ : V,
        p₁ ∈ Q → p₂ ∈ Q → q₁ ∈ Q → q₂ ∈ Q →
        p₁ ≠ p₂ → p₁ ≠ q₁ → p₁ ≠ q₂ → p₂ ≠ q₁ → p₂ ≠ q₂ → q₁ ≠ q₂ →
        ¬ (H.Adj a p₁ ∧ H.Adj a p₂) → ¬ (H.Adj p₁ a ∧ H.Adj p₁ p₂) → ¬ (H.Adj p₂ a ∧ H.Adj p₂ p₁) →
        ¬ (H.Adj b q₁ ∧ H.Adj b q₂) → ¬ (H.Adj q₁ b ∧ H.Adj q₁ q₂) → ¬ (H.Adj q₂ b ∧ H.Adj q₂ q₁) →
        OMA.S_opg_jorgensens_conjecture.HasK6Minor G := by
      intro p₁ p₂ q₁ q₂ hp1 hp2 hq1 hq2 h12 h13 h14 h23 h24 h34 ha1 ha2 ha3 hb1 hb2 hb3
      have hQeq : Q = {p₁, p₂, q₁, q₂} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · rw [hQcard, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
            Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
      have hQ₁sub : ({p₁, p₂} : Finset V) ⊆ Q := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hQdiff : Q \ {p₁, p₂} = {q₁, q₂} := by
        rw [hQeq]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hz, hnot⟩
          rcases hz with rfl | rfl | rfl | rfl
          · exact absurd (Or.inl rfl) hnot
          · exact absurd (Or.inr rfl) hnot
          · exact Or.inl rfl
          · exact Or.inr rfl
        · intro hz
          rcases hz with rfl | rfl
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [h13.symm, h23.symm]⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [h14.symm, h24.symm]⟩
      have hne_a : ∀ z ∈ Q, a ≠ z := fun z hz h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
      have hne_b : ∀ z ∈ Q, b ≠ z := fun z hz h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
      refine finish_Q1 {p₁, p₂} hQ₁sub (Finset.card_pair h12) ?_ ?_
      · exact no_cherry_3 a p₁ p₂ (hne_a p₁ hp1) (hne_a p₂ hp2) h12 ha1 ha2 ha3
      · rw [hQdiff]
        exact no_cherry_3 b q₁ q₂ (hne_b q₁ hq1) (hne_b q₂ hq2) h34 hb1 hb2 hb3
    -- Split by |Na ∩ Nb| ∈ {0, 1, 2}!
    have hinter_le : (Na ∩ Nb).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
    by_cases h0 : (Na ∩ Nb).card = 0
    · -- Disjoint: put Q₁ = Nb (a has 0 edges to Nb!), Q₂ = Na (b has 0 edges to Na!)!
      have hdisj : Disjoint Na Nb := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      obtain ⟨x, y, hxy, hNaeq⟩ := Finset.card_eq_two.mp hNacard
      obtain ⟨z, w, hzw, hNbeq⟩ := Finset.card_eq_two.mp hNbcard
      have hxNa : x ∈ Na := by rw [hNaeq]; simp
      have hyNa : y ∈ Na := by rw [hNaeq]; simp
      have hzNb : z ∈ Nb := by rw [hNbeq]; simp
      have hwNb : w ∈ Nb := by rw [hNbeq]; simp
      have hzx : z ≠ x := fun h => Finset.disjoint_left.mp hdisj hxNa (h ▸ hzNb)
      have hzy : z ≠ y := fun h => Finset.disjoint_left.mp hdisj hyNa (h ▸ hzNb)
      have hwx : w ≠ x := fun h => Finset.disjoint_left.mp hdisj hxNa (h ▸ hwNb)
      have hwy : w ≠ y := fun h => Finset.disjoint_left.mp hdisj hyNa (h ▸ hwNb)
      have hnaz : ¬ H.Adj a z := fun h => Finset.disjoint_left.mp hdisj ((hNa_iff z (hNb_sub_Q hzNb)).mp h) hzNb
      have hnaw : ¬ H.Adj a w := fun h => Finset.disjoint_left.mp hdisj ((hNa_iff w (hNb_sub_Q hwNb)).mp h) hwNb
      have hnbx : ¬ H.Adj b x := fun h => Finset.disjoint_left.mp hdisj hxNa ((hNb_iff x (hNa_sub_Q hxNa)).mp h)
      have hnby : ¬ H.Adj b y := fun h => Finset.disjoint_left.mp hdisj hyNa ((hNb_iff y (hNa_sub_Q hyNa)).mp h)
      exact try_pair z w x y (hNb_sub_Q hzNb) (hNb_sub_Q hwNb) (hNa_sub_Q hxNa) (hNa_sub_Q hyNa)
        hzw hzx hzy hwx hwy hxy
        (fun h => hnaz h.1) (fun h => hnaz h.1.symm) (fun h => hnaw h.1.symm)
        (fun h => hnbx h.1) (fun h => hnbx h.1.symm) (fun h => hnby h.1.symm)
    · by_cases h2 : (Na ∩ Nb).card = 2
      · -- Na = Nb = {x, y}, Q \ Na = {z, w}!
        have hNa_eq_Nb : Na = Nb := by
          have h1 : Na ∩ Nb = Na := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have h2' : Na ∩ Nb = Nb := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          rw [← h1, h2']
        obtain ⟨x, y, hxy, hNaeq⟩ := Finset.card_eq_two.mp hNacard
        have hQrem : (Q \ Na).card = 2 := by rw [Finset.card_sdiff_of_subset hNa_sub_Q, hQcard, hNacard]
        obtain ⟨z, w, hzw, hQremeq⟩ := Finset.card_eq_two.mp hQrem
        have hxNa : x ∈ Na := by rw [hNaeq]; simp
        have hyNa : y ∈ Na := by rw [hNaeq]; simp
        have hz_rem : z ∈ Q \ Na := by rw [hQremeq]; simp
        have hw_rem : w ∈ Q \ Na := by rw [hQremeq]; simp
        have hxQ : x ∈ Q := hNa_sub_Q hxNa
        have hyQ : y ∈ Q := hNa_sub_Q hyNa
        have hzQ : z ∈ Q := (Finset.mem_sdiff.mp hz_rem).1
        have hwQ : w ∈ Q := (Finset.mem_sdiff.mp hw_rem).1
        have hxz : x ≠ z := fun h => (Finset.mem_sdiff.mp hz_rem).2 (h ▸ hxNa)
        have hxw : x ≠ w := fun h => (Finset.mem_sdiff.mp hw_rem).2 (h ▸ hxNa)
        have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp hz_rem).2 (h ▸ hyNa)
        have hyw : y ≠ w := fun h => (Finset.mem_sdiff.mp hw_rem).2 (h ▸ hyNa)
        have hnaz : ¬ H.Adj a z := fun h => (Finset.mem_sdiff.mp hz_rem).2 ((hNa_iff z hzQ).mp h)
        have hnaw : ¬ H.Adj a w := fun h => (Finset.mem_sdiff.mp hw_rem).2 ((hNa_iff w hwQ).mp h)
        have hnbz : ¬ H.Adj b z := fun h => (Finset.mem_sdiff.mp hz_rem).2 (hNa_eq_Nb ▸ (hNb_iff z hzQ).mp h)
        have hnbw : ¬ H.Adj b w := fun h => (Finset.mem_sdiff.mp hw_rem).2 (hNa_eq_Nb ▸ (hNb_iff w hwQ).mp h)
        -- Try ({x, z}, {y, w}) if ¬ x ~ z ∧ ¬ y ~ w; else try ({x, w}, {y, z})!
        by_cases h1 : ¬ H.Adj x z ∧ ¬ H.Adj y w
        · exact try_pair x z y w hxQ hzQ hyQ hwQ hxz hxy hxw hyz.symm hzw hyw
            (fun h => hnaz h.2) (fun h => h1.1 h.2) (fun h => hnaz h.1.symm)
            (fun h => hnbw h.2) (fun h => h1.2 h.2) (fun h => hnbw h.1.symm)
        · by_cases h2' : ¬ H.Adj x w ∧ ¬ H.Adj y z
          · exact try_pair x w y z hxQ hwQ hyQ hzQ hxw hxy hxz hyw.symm hzw.symm hyz
              (fun h => hnaw h.2) (fun h => h2'.1 h.2) (fun h => hnaw h.1.symm)
              (fun h => hnbz h.2) (fun h => h2'.2 h.2) (fun h => hnbz h.1.symm)
          · -- Both fail! Each of x, y already has a and b as neighbors, so at most 1 neighbor in {y,z,w}/{x,z,w}!
            -- Hence x ~ z and y ~ z (or x ~ w and y ~ w)! Then x, y ∈ D3 and ¬ x ~ y -> contradicts hrule1!
            have hax : H.Adj a x := (hNa_iff x hxQ).mpr hxNa
            have hbx : H.Adj b x := (hNb_iff x hxQ).mpr (hNa_eq_Nb ▸ hxNa)
            have hay : H.Adj a y := (hNa_iff y hyQ).mpr hyNa
            have hby : H.Adj b y := (hNb_iff y hyQ).mpr (hNa_eq_Nb ▸ hyNa)
            have x_atmost1 : ∀ u v : V, u ∈ Q → v ∈ Q → u ≠ v → H.Adj x u → H.Adj x v → False := by
              intro u v huQ hvQ huv hxu hxv
              have hsub : ({a, b, u, v} : Finset V) ⊆ H.neighborFinset x := by
                intro t ht; rw [SimpleGraph.mem_neighborFinset]
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact hax.symm
                · exact hbx.symm
                · exact hxu
                · exact hxv
              have hau : a ≠ u := fun h => (Finset.mem_sdiff.mp huQ).2 (by simp [h])
              have hav : a ≠ v := fun h => (Finset.mem_sdiff.mp hvQ).2 (by simp [h])
              have hbu : b ≠ u := fun h => (Finset.mem_sdiff.mp huQ).2 (by simp [h])
              have hbv : b ≠ v := fun h => (Finset.mem_sdiff.mp hvQ).2 (by simp [h])
              have h4 := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp [hab, hau, hav]),
                Finset.card_insert_of_notMem (by simp [hbu, hbv]),
                Finset.card_pair huv, SimpleGraph.card_neighborFinset_eq_degree] at h4
              have := hHdeg x; omega
            have y_atmost1 : ∀ u v : V, u ∈ Q → v ∈ Q → u ≠ v → H.Adj y u → H.Adj y v → False := by
              intro u v huQ hvQ huv hyu hyv
              have hsub : ({a, b, u, v} : Finset V) ⊆ H.neighborFinset y := by
                intro t ht; rw [SimpleGraph.mem_neighborFinset]
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact hay.symm
                · exact hby.symm
                · exact hyu
                · exact hyv
              have hau : a ≠ u := fun h => (Finset.mem_sdiff.mp huQ).2 (by simp [h])
              have hav : a ≠ v := fun h => (Finset.mem_sdiff.mp hvQ).2 (by simp [h])
              have hbu : b ≠ u := fun h => (Finset.mem_sdiff.mp huQ).2 (by simp [h])
              have hbv : b ≠ v := fun h => (Finset.mem_sdiff.mp hvQ).2 (by simp [h])
              have h4 := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp [hab, hau, hav]),
                Finset.card_insert_of_notMem (by simp [hbu, hbv]),
                Finset.card_pair huv, SimpleGraph.card_neighborFinset_eq_degree] at h4
              have := hHdeg y; omega
            have contra_same : ∀ t : V, t ∈ Q → t ≠ x → t ≠ y → H.Adj x t → H.Adj y t → False := by
              intro t htQ htx hty hxt hyt
              have hxy_n : ¬ H.Adj x y := fun hadj => x_atmost1 y t hyQ htQ hty.symm hadj hxt
              have hmemD : ∀ p : V, p ∈ Q → H.Adj a p → H.Adj b p → H.Adj p t → p ≠ t → p ∈ D3 := by
                intro p hpQ hap hbp hpt _
                have hsub : ({a, b, t} : Finset V) ⊆ H.neighborFinset p ∩ R := by
                  intro s hs; refine Finset.mem_inter.mpr ⟨?_, ?_⟩
                  · rw [SimpleGraph.mem_neighborFinset]
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                    rcases hs with rfl | rfl | rfl
                    · exact hap.symm
                    · exact hbp.symm
                    · exact hpt
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                    rcases hs with rfl | rfl | rfl
                    · exact haR
                    · exact hbR
                    · exact (Finset.mem_sdiff.mp htQ).1
                have hat : a ≠ t := fun h => (Finset.mem_sdiff.mp htQ).2 (by simp [h])
                have hbt : b ≠ t := fun h => (Finset.mem_sdiff.mp htQ).2 (by simp [h])
                have h3 : 3 ≤ (H.neighborFinset p ∩ R).card := by
                  have := Finset.card_le_card hsub
                  rwa [Finset.card_insert_of_notMem (by simp [hab, hat]), Finset.card_pair hbt] at this
                have hle : (H.neighborFinset p ∩ R).card ≤ 3 :=
                  (Finset.card_le_card Finset.inter_subset_left).trans
                    (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hHdeg p)
                exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpQ).1, by omega⟩
              have hxD := hmemD x hxQ hax hbx hxt htx.symm
              have hyD := hmemD y hyQ hay hby hyt hty.symm
              exact hxy_n (hrule1 x hxD y hyD hxy)
            -- Now h1 and h2' are both false:
            exfalso
            by_cases hxz' : H.Adj x z
            · have hnxw : ¬ H.Adj x w := fun h => x_atmost1 z w hzQ hwQ hzw hxz' h
              have hyz' : H.Adj y z := by
                by_contra hn; exact h2' ⟨hnxw, hn⟩
              exact contra_same z hzQ hxz.symm hyz.symm hxz' hyz'
            · have hyw' : H.Adj y w := by
                by_contra hn; exact h1 ⟨hxz', hn⟩
              have hnyz : ¬ H.Adj y z := fun h => y_atmost1 z w hzQ hwQ hzw h hyw'
              have hxw' : H.Adj x w := by
                by_contra hn; exact h2' ⟨hn, hnyz⟩
              exact contra_same w hwQ hxw.symm hyw.symm hxw' hyw'
      · -- |Na ∩ Nb| = 1! Write Na = {x, y}, Nb = {x, z}, Q \ {x, y, z} = {w}!
        have h1card : (Na ∩ Nb).card = 1 := by omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1card
        have hx_in : x ∈ Na ∩ Nb := by rw [hx_eq]; simp
        have hxNa : x ∈ Na := (Finset.mem_inter.mp hx_in).1
        have hxNb : x ∈ Nb := (Finset.mem_inter.mp hx_in).2
        have hNa_er : (Na.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxNa, hNacard]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hNa_er
        have hNb_er : (Nb.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxNb, hNbcard]
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hNb_er
        have hy_mem : y ∈ Na.erase x := by rw [hy_eq]; simp
        have hz_mem : z ∈ Nb.erase x := by rw [hz_eq]; simp
        have hyNa : y ∈ Na := Finset.mem_of_mem_erase hy_mem
        have hzNb : z ∈ Nb := Finset.mem_of_mem_erase hz_mem
        have hxy : x ≠ y := (Finset.ne_of_mem_erase hy_mem).symm
        have hxz : x ≠ z := (Finset.ne_of_mem_erase hz_mem).symm
        have hy_nNb : y ∉ Nb := fun h => by
          have : y ∈ Na ∩ Nb := Finset.mem_inter.mpr ⟨hyNa, h⟩
          rw [hx_eq] at this; exact hxy.symm (Finset.mem_singleton.mp this)
        have hz_nNa : z ∉ Na := fun h => by
          have : z ∈ Na ∩ Nb := Finset.mem_inter.mpr ⟨h, hzNb⟩
          rw [hx_eq] at this; exact hxz.symm (Finset.mem_singleton.mp this)
        have hyz : y ≠ z := fun h => hy_nNb (h ▸ hzNb)
        have hxQ : x ∈ Q := hNa_sub_Q hxNa
        have hyQ : y ∈ Q := hNa_sub_Q hyNa
        have hzQ : z ∈ Q := hNb_sub_Q hzNb
        have hQrem : (Q \ {x, y, z}).card = 1 := by
          have hsub : ({x, y, z} : Finset V) ⊆ Q := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          rw [Finset.card_sdiff_of_subset hsub, hQcard,
            Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hQrem
        have hw_mem : w ∈ Q \ {x, y, z} := by rw [hw_eq]; simp
        have hwQ : w ∈ Q := (Finset.mem_sdiff.mp hw_mem).1
        have hw_ne : w ≠ x ∧ w ≠ y ∧ w ≠ z := by
          have := (Finset.mem_sdiff.mp hw_mem).2; simp at this; exact this
        have hw_nNa : w ∉ Na := fun h => by
          have hsub : ({x, y} : Finset V) ⊆ Na := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> assumption
          have heq : Na = {x, y} := (Finset.eq_of_subset_of_card_le hsub (by rw [hNacard, Finset.card_pair hxy])).symm
          rw [heq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · exact hw_ne.1 h
          · exact hw_ne.2.1 h
        have hw_nNb : w ∉ Nb := fun h => by
          have hsub : ({x, z} : Finset V) ⊆ Nb := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> assumption
          have heq : Nb = {x, z} := (Finset.eq_of_subset_of_card_le hsub (by rw [hNbcard, Finset.card_pair hxz])).symm
          rw [heq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · exact hw_ne.1 h
          · exact hw_ne.2.2 h
        have hnaz : ¬ H.Adj a z := fun h => hz_nNa ((hNa_iff z hzQ).mp h)
        have hnaw : ¬ H.Adj a w := fun h => hw_nNa ((hNa_iff w hwQ).mp h)
        have hnby : ¬ H.Adj b y := fun h => hy_nNb ((hNb_iff y hyQ).mp h)
        have hnbw : ¬ H.Adj b w := fun h => hw_nNb ((hNb_iff w hwQ).mp h)
        -- If ¬ H.Adj x y: use Q₁ = {z, w}, Q₂ = {x, y}!
        by_cases hxyH : H.Adj x y
        · -- x has 3 neighbors {a, b, y}, so ¬ H.Adj x w!
          have hax : H.Adj a x := (hNa_iff x hxQ).mpr hxNa
          have hbx : H.Adj b x := (hNb_iff x hxQ).mpr hxNb
          have hay : H.Adj a y := (hNa_iff y hyQ).mpr hyNa
          have hnxw : ¬ H.Adj x w := by
            intro hxw
            have hsub : ({a, b, y, w} : Finset V) ⊆ H.neighborFinset x := by
              intro t ht; rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · exact hax.symm
              · exact hbx.symm
              · exact hxyH
              · exact hxw
            have hay' : a ≠ y := fun h => (Finset.mem_sdiff.mp hyQ).2 (by simp [h])
            have haw' : a ≠ w := fun h => (Finset.mem_sdiff.mp hwQ).2 (by simp [h])
            have hby' : b ≠ y := fun h => (Finset.mem_sdiff.mp hyQ).2 (by simp [h])
            have hbw' : b ≠ w := fun h => (Finset.mem_sdiff.mp hwQ).2 (by simp [h])
            have h4 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hab, hay', haw']),
              Finset.card_insert_of_notMem (by simp [hby', hbw']),
              Finset.card_pair hw_ne.2.1.symm, SimpleGraph.card_neighborFinset_eq_degree] at h4
            have := hHdeg x; omega
          -- If ¬ H.Adj y z: use Q₁ = {x, w}, Q₂ = {y, z}!
          by_cases hyzH : H.Adj y z
          · -- Then y has 3 neighbors {a, x, z} in R -> y ∈ D3, and ¬ H.Adj b y -> contradicts hrule1!
            exfalso
            have hsub : ({a, x, z} : Finset V) ⊆ H.neighborFinset y ∩ R := by
              intro t ht; refine Finset.mem_inter.mpr ⟨?_, ?_⟩
              · rw [SimpleGraph.mem_neighborFinset]
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl
                · exact hay.symm
                · exact hxyH.symm
                · exact hyzH
              · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl
                · exact haR
                · exact (Finset.mem_sdiff.mp hxQ).1
                · exact (Finset.mem_sdiff.mp hzQ).1
            have hax' : a ≠ x := fun h => (Finset.mem_sdiff.mp hxQ).2 (by simp [h])
            have haz' : a ≠ z := fun h => (Finset.mem_sdiff.mp hzQ).2 (by simp [h])
            have h3 : 3 ≤ (H.neighborFinset y ∩ R).card := by
              have := Finset.card_le_card hsub
              rwa [Finset.card_insert_of_notMem (by simp [hax', haz']), Finset.card_pair hxz] at this
            have hle : (H.neighborFinset y ∩ R).card ≤ 3 :=
              (Finset.card_le_card Finset.inter_subset_left).trans
                (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hHdeg y)
            have hyD : y ∈ D3 := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyQ).1, by omega⟩
            have hby_ne : b ≠ y := fun h => (Finset.mem_sdiff.mp hyQ).2 (by simp [h])
            exact hnby (hrule1 b hbD y hyD hby_ne)
          · exact try_pair x w y z hxQ hwQ hyQ hzQ hw_ne.1.symm hxy hxz hw_ne.2.1 hw_ne.2.2 hyz
              (fun h => hnaw h.2) (fun h => hnxw h.2) (fun h => hnaw h.1.symm)
              (fun h => hnby h.1) (fun h => hnby h.1.symm) (fun h => hyzH h.2.symm)
        · exact try_pair z w x y hzQ hwQ hxQ hyQ hw_ne.2.2.symm hxz.symm hyz.symm hw_ne.1 hw_ne.2.1 hxy
            (fun h => hnaz h.1) (fun h => hnaz h.1.symm) (fun h => hnaw h.1.symm)
            (fun h => hnby h.2) (fun h => hxyH h.2) (fun h => hnby h.1.symm)
  -- Case 4c: D3.card ≤ 1! Double-counting on the 10 3+3 splits of R!
  have hD3le1 : D3.card ≤ 1 := by omega
  obtain ⟨r₀, hr₀R⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  let Splits := (R.powersetCard 3).filter (fun S => r₀ ∈ S)
  have hSplits_card : Splits.card = 10 := by
    have hbij : Splits.card = ((R.erase r₀).powersetCard 2).card := by
      refine Finset.card_bij (fun S _ => S.erase r₀) ?_ ?_ ?_
      · intro S hS
        have hSf := Finset.mem_filter.mp hS
        have hSp := Finset.mem_powersetCard.mp hSf.1
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase r₀ hSp.1, ?_⟩
        rw [Finset.card_erase_of_mem hSf.2, hSp.2]
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := (Finset.mem_filter.mp hS₁).2
        have h2 := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro T hT
        have hTp := Finset.mem_powersetCard.mp hT
        have hr₀_notT : r₀ ∉ T := fun h => (Finset.mem_erase.mp (hTp.1 h)).1 rfl
        refine ⟨insert r₀ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hr₀R, hTp.1.trans (Finset.erase_subset r₀ R)⟩,
           by rw [Finset.card_insert_of_notMem hr₀_notT, hTp.2]⟩,
          Finset.mem_insert_self r₀ T⟩, Finset.erase_insert hr₀_notT⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hr₀R, hRcard]
    rfl
  -- Map any 3-element subset T ⊆ R to its unique representative in Splits (either T or R \ T)!
  let rep : Finset V → Finset V := fun T => if r₀ ∈ T then T else R \ T
  have hrep_mem : ∀ T ⊆ R, T.card = 3 → rep T ∈ Splits := by
    intro T hTsub hTcard
    dsimp only [rep]
    split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hTsub, hRcard, hTcard]⟩,
        Finset.mem_sdiff.mpr ⟨hr₀R, h⟩⟩
  -- Cherry-bad splits: image of all triples {u, v, w} with u ∈ R and {v, w} ⊆ N_R(u) of size 2!
  let BadCh : Finset (Finset V) :=
    R.biUnion (fun u => ((H.neighborFinset u ∩ R).powersetCard 2).image (fun P => rep (insert u P)))
  have hBadCh_card : BadCh.card ≤ ∑ u ∈ R, ((H.neighborFinset u ∩ R).card).choose 2 := by
    refine (Finset.card_biUnion_le).trans ?_
    refine Finset.sum_le_sum ?_
    intro u _
    exact Finset.card_image_le.trans (by rw [Finset.card_powersetCard])
  -- I-blocked splits: image of all x ∈ I with |N_H(x) ∩ R| = 3!
  let I3 := I.filter (fun x => (H.neighborFinset x ∩ R).card = 3)
  let BadI : Finset (Finset V) := I3.image (fun x => rep (H.neighborFinset x ∩ R))
  have hBadI_le_I3 : BadI.card ≤ I3.card := Finset.card_image_le
  have hI3_le4 : I3.card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ I)).trans (by omega)
  -- Double-count edges between I and R: 3 * I3.card ≤ ∑ x ∈ I, |N_H(x) ∩ R| = ∑ u ∈ R, |N_H(u) ∩ I| ≤ 18 - ∑ u ∈ R, deg_R(u)!
  have h3I3_le : 3 * I3.card + ∑ u ∈ R, (H.neighborFinset u ∩ R).card ≤ 18 := by
    have h1 : 3 * I3.card ≤ ∑ x ∈ I, (H.neighborFinset x ∩ R).card := by
      calc 3 * I3.card = ∑ _x ∈ I3, 3 := by simp [mul_comm]
        _ = ∑ x ∈ I3, (H.neighborFinset x ∩ R).card :=
            Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2.symm)
        _ ≤ ∑ x ∈ I, (H.neighborFinset x ∩ R).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) (fun _ _ _ => Nat.zero_le _)
    have h2 : ∑ x ∈ I, (H.neighborFinset x ∩ R).card = ∑ u ∈ R, (H.neighborFinset u ∩ I).card := by
      have aux : ∀ A B : Finset V, ∑ a ∈ A, (H.neighborFinset a ∩ B).card =
          ∑ a ∈ A, ∑ b ∈ B, if H.Adj a b then 1 else 0 := by
        intro A B
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.card_filter]
        congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [aux I R, aux R I, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun x _ => by
        by_cases h : H.Adj x u
        · simp [h, h.symm]
        · have h' : ¬ H.Adj u x := fun h2 => h h2.symm
          simp [h, h']))
    have h3 : ∀ u ∈ R, (H.neighborFinset u ∩ I).card + (H.neighborFinset u ∩ R).card ≤ 3 := by
      intro u _
      have hdisj : Disjoint (H.neighborFinset u ∩ I) (H.neighborFinset u ∩ R) :=
        Finset.disjoint_left.mpr (fun z hz1 hz2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2 (Finset.mem_inter.mp hz1).2)
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)).trans
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hHdeg u)
    have h4 : ∑ u ∈ R, ((H.neighborFinset u ∩ I).card + (H.neighborFinset u ∩ R).card) ≤ 18 := by
      calc ∑ u ∈ R, ((H.neighborFinset u ∩ I).card + (H.neighborFinset u ∩ R).card)
          ≤ ∑ _u ∈ R, 3 := Finset.sum_le_sum h3
        _ = 18 := by simp [hRcard]
    rw [Finset.sum_add_distrib] at h4
    omega
  -- Express ∑ choose(deg_R u, 2) and ∑ deg_R u via n3 = D3.card and n2 = D2.card!
  let D2 := R.filter (fun u => (H.neighborFinset u ∩ R).card = 2)
  have hD23_disj : Disjoint D3 D2 := Finset.disjoint_left.mpr (fun u h3 h2 => by
    have := (Finset.mem_filter.mp h3).2; have := (Finset.mem_filter.mp h2).2; omega)
  have hD23_le6 : D3.card + D2.card ≤ 6 := by
    rw [← Finset.card_union_of_disjoint hD23_disj]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ R) (Finset.filter_subset _ R))).trans
      (by omega)
  have hch_eq : ∑ u ∈ R, ((H.neighborFinset u ∩ R).card).choose 2 = 3 * D3.card + D2.card := by
    have hsplit : ∀ u ∈ R, ((H.neighborFinset u ∩ R).card).choose 2 =
        (if (H.neighborFinset u ∩ R).card = 3 then 3 else 0) +
        (if (H.neighborFinset u ∩ R).card = 2 then 1 else 0) := by
      intro u _
      have hle : (H.neighborFinset u ∩ R).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hHdeg u)
      interval_cases (H.neighborFinset u ∩ R).card <;> decide
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp [D3, D2, Finset.sum_ite, Finset.filter_filter, mul_comm]
  have hdeg_ge : 3 * D3.card + 2 * D2.card ≤ ∑ u ∈ R, (H.neighborFinset u ∩ R).card := by
    have h1 : ∀ u ∈ R,
        (if (H.neighborFinset u ∩ R).card = 3 then 3 else 0) +
        (if (H.neighborFinset u ∩ R).card = 2 then 2 else 0) ≤ (H.neighborFinset u ∩ R).card := by
      intro u _
      split_ifs <;> omega
    calc 3 * D3.card + 2 * D2.card
        = ∑ u ∈ R, ((if (H.neighborFinset u ∩ R).card = 3 then 3 else 0) +
            (if (H.neighborFinset u ∩ R).card = 2 then 2 else 0)) := by
          rw [Finset.sum_add_distrib]
          simp [D3, D2, Finset.sum_ite, Finset.filter_filter, mul_comm]
      _ ≤ ∑ u ∈ R, (H.neighborFinset u ∩ R).card := Finset.sum_le_sum h1
  have hev_R := even_sum_deg_on H R
  obtain ⟨m_e, hm_e⟩ := hev_R
  have hbad_lt10 : (BadCh ∪ BadI).card < 10 := by
    have h1 := Finset.card_union_le BadCh BadI
    omega
  have hgood_ne : (Splits \ (BadCh ∪ BadI)).Nonempty :=
    Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter Splits (BadCh ∪ BadI)
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Splits) (s₂ := BadCh ∪ BadI))
      omega)
  obtain ⟨B₁, hB₁_mem⟩ := hgood_ne
  have hB₁_sp := Finset.mem_filter.mp (Finset.mem_sdiff.mp hB₁_mem).1
  have hB₁_not := (Finset.mem_sdiff.mp hB₁_mem).2
  have hB₁_notCh : B₁ ∉ BadCh := fun h => hB₁_not (Finset.mem_union_left _ h)
  have hB₁_notI : B₁ ∉ BadI := fun h => hB₁_not (Finset.mem_union_right _ h)
  have hB₁_sub : B₁ ⊆ R := (Finset.mem_powersetCard.mp hB₁_sp.1).1
  have hB₁_card : B₁.card = 3 := (Finset.mem_powersetCard.mp hB₁_sp.1).2
  have hr₀_B₁ : r₀ ∈ B₁ := hB₁_sp.2
  have hrep_B₁ : rep B₁ = B₁ := if_pos hr₀_B₁
  have hrep_B₂ : rep (R \ B₁) = B₁ := by
    dsimp only [rep]
    rw [if_neg (fun h => (Finset.mem_sdiff.mp h).2 hr₀_B₁), Finset.sdiff_sdiff_eq_self hB₁_sub]
  have hno_ch : ∀ S : Finset V, S ⊆ R → S.card = 3 → rep S = B₁ →
      ∀ u ∈ S, (H.neighborFinset u ∩ S).card ≤ 1 := by
    intro S hSsub hScard hrepS u huS
    by_contra hgt; push Not at hgt
    obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hgt
    have hu_notP : u ∉ P := fun h => H.loopless.irrefl u ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hPsub h)).1)
    have hSeq : insert u P = S := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨huS, hPsub.trans Finset.inter_subset_right⟩
      · rw [Finset.card_insert_of_notMem hu_notP, hPcard, hScard]
    have hP_NR : P ∈ (H.neighborFinset u ∩ R).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨hPsub.trans (Finset.inter_subset_inter_left hSsub), hPcard⟩
    have hmem : B₁ ∈ BadCh := by
      rw [← hrepS, ← hSeq]
      exact Finset.mem_biUnion.mpr ⟨u, hSsub huS, Finset.mem_image.mpr ⟨P, hP_NR, rfl⟩⟩
    exact hB₁_notCh hmem
  have hno_blk : ∀ S : Finset V, S ⊆ R → S.card = 3 → rep S = B₁ →
      ∀ x ∈ I, ∃ a ∈ S, G.Adj x a := by
    intro S hSsub hScard hrepS x hxI
    by_contra hall; push Not at hall
    have hsub : S ⊆ H.neighborFinset x ∩ R := by
      intro a ha
      have hxa : x ≠ a := fun h => (Finset.mem_sdiff.mp (hSsub ha)).2 (h ▸ hxI)
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hxa, hall a ha⟩, hSsub ha⟩
    have hle : (H.neighborFinset x ∩ R).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hHdeg x)
    have hge : 3 ≤ (H.neighborFinset x ∩ R).card := hScard ▸ Finset.card_le_card hsub
    have h3 : (H.neighborFinset x ∩ R).card = 3 := by omega
    have heq : H.neighborFinset x ∩ R = S :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [h3, hScard])).symm
    have hmem : B₁ ∈ BadI := by
      rw [← hrepS, ← heq]
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxI, h3⟩, rfl⟩
    exact hB₁_notI hmem
  exact build_33 B₁ hB₁_sub hB₁_card
    (hno_ch B₁ hB₁_sub hB₁_card hrep_B₁)
    (hno_ch (R \ B₁) Finset.sdiff_subset (by rw [Finset.card_sdiff_of_subset hB₁_sub, hRcard, hB₁_card]) hrep_B₂)
    (hno_blk B₁ hB₁_sub hB₁_card hrep_B₁)
    (hno_blk (R \ B₁) Finset.sdiff_subset (by rw [Finset.card_sdiff_of_subset hB₁_sub, hRcard, hB₁_card]) hrep_B₂)

end Basic

end OMA.Aux_jorgensen_10

theorem OMA.solution : OMA.R_opg_jorgensens_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro V _ G _ hcard hconn hnoK6
  classical
  have hdeg := OMA.Aux_jorgensen_10.compl_deg_le_three G hcard hconn
  rcases OMA.Aux_jorgensen_10.exists_k4_or_ind4 Gᶜ hcard hdeg with ⟨C, hCcard, hCcl⟩ | ⟨I, hIcard, hIcl⟩
  · exact False.elim (hnoK6 (OMA.Aux_jorgensen_10.k6_of_k4 G hcard hdeg C hCcard hCcl))
  · exact False.elim (hnoK6 (OMA.Aux_jorgensen_10.k6_of_ind4 G hcard hdeg I hIcard hIcl))
