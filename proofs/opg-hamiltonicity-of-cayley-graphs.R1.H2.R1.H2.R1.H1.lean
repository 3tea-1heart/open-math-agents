import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1_H2_R1

-- Step opg-hamiltonicity-of-cayley-graphs.R1.H2.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

open SimpleGraph OMA.S_opg_hamiltonicity_of_cayley_graphs

namespace OMA.P_Cayley_Le10

private lemma isHamiltonian_of_cycle_list {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : List V) (hlen : L.length = Fintype.card V)
    (hge3 : 3 ≤ L.length) (hnd : L.Nodup)
    (hstep : ∀ (i : ℕ) (h : i + 1 < L.length), G.Adj L[i] L[i + 1])
    (hclose : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega))) :
    G.IsHamiltonian := by
  have hwalk : ∀ (x : V) (t : List V),
      (∀ (i : ℕ) (h : i + 1 < (x :: t).length), G.Adj (x :: t)[i] (x :: t)[i + 1]) →
      ∀ (v : V), (x :: t)[(x :: t).length - 1]'(by simp) = v →
      ∃ p : G.Walk x v, p.support = x :: t := by
    intro x t
    induction t generalizing x with
    | nil =>
      intro _ v hv
      simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hv
      subst hv
      exact ⟨.nil, rfl⟩
    | cons y rest ih =>
      intro hs v hv
      have hxy : G.Adj x y := hs 0 (by simp)
      have hs' : ∀ (i : ℕ) (h : i + 1 < (y :: rest).length), G.Adj (y :: rest)[i] (y :: rest)[i + 1] :=
        fun i hi => hs (i + 1) (by simpa using hi)
      have hv' : (y :: rest)[(y :: rest).length - 1]'(by simp) = v := by
        simpa using hv
      obtain ⟨p, hp⟩ := ih y hs' v hv'
      exact ⟨.cons hxy p, by rw [SimpleGraph.Walk.support_cons, hp]⟩
  cases L with
  | nil => simp at hge3
  | cons x t =>
    let lastV := (x :: t)[(x :: t).length - 1]'(by simp)
    obtain ⟨p, hp⟩ := hwalk x t hstep lastV rfl
    let c : G.Walk x x := p.concat hclose
    intro _
    refine ⟨x, c, ?_⟩
    have hcsup : c.support = (x :: t) ++ [x] := by
      simp [c, SimpleGraph.Walk.support_concat, hp]
    have htail : c.support.tail = t ++ [x] := by
      rw [hcsup]; simp
    have htail_nd : c.support.tail.Nodup := by
      rw [htail]
      rw [List.nodup_cons] at hnd
      rw [List.nodup_append]
      exact ⟨hnd.2, List.nodup_singleton x, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact fun h => hnd.1 (h ▸ ha)⟩
    have hclen_eq : c.length = (x :: t).length := by
      have := SimpleGraph.Walk.length_support c
      rw [hcsup] at this
      simp at this ⊢
      omega
    have hclen : 3 ≤ c.length := by omega
    have hc_ne : c ≠ .nil := by
      intro h; rw [h] at hclen; simp at hclen
    have htrail : c.IsTrail := by
      refine ⟨?_⟩
      have hedge_len : c.edges.length = c.length := SimpleGraph.Walk.length_edges c
      have hsup_len : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hget : ∀ (k : Fin c.edges.length),
          c.edges[k.val] = s(c.support[k.val]'(by omega), c.support[k.val + 1]'(by omega)) := by
        intro k
        rw [SimpleGraph.Walk.getElem_edges (p := c) k.isLt,
          SimpleGraph.Walk.getVert_eq_support_getElem c (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
      dsimp only at hij
      rw [hget i, hget j, Sym2.eq_iff] at hij
      have hsub_nd : ∀ {a b : ℕ} (ha : a < c.length) (hb : b < c.length),
          c.support[a]'(by omega) = c.support[b]'(by omega) → a = b := by
        intro a b ha hb heq
        have ha' : a < (x :: t).length := by omega
        have hb' : b < (x :: t).length := by omega
        simp only [hcsup, List.getElem_append_left ha', List.getElem_append_left hb'] at heq
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb'⟩) heq
        exact Fin.mk.inj this
      have hlast_eq : c.support[c.length]'(by omega) = c.support[0]'(by omega) := by
        simp only [hcsup]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        simp [hclen_eq]
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Fin.ext (hsub_nd (by omega) (by omega) h1)
      · -- c.support[i] = c.support[j+1] and c.support[i+1] = c.support[j]
        by_cases hi1 : i.val + 1 < c.length
        · by_cases hj1 : j.val + 1 < c.length
          · have e1 := hsub_nd (by omega) hj1 h1
            have e2 := hsub_nd hi1 (by omega) h2
            omega
          · have hj_eq : j.val + 1 = c.length := by omega
            have h1' : c.support[i.val]'(by omega) = c.support[0]'(by omega) := by
              rw [h1]; convert hlast_eq
            have e1 := hsub_nd (by omega) (by omega) h1'
            have e2 := hsub_nd hi1 (by omega) h2
            omega
        · have hi_eq : i.val + 1 = c.length := by omega
          by_cases hj1 : j.val + 1 < c.length
          · have h2' : c.support[0]'(by omega) = c.support[j.val]'(by omega) := by
              rw [← h2]; convert hlast_eq.symm
            have e2 := hsub_nd (by omega) (by omega) h2'
            have e1 := hsub_nd (by omega) hj1 h1
            omega
          · have hj_eq : j.val + 1 = c.length := by omega
            exact Fin.ext (by omega)
    have hcyc : c.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      exact ⟨htrail, hc_ne, htail_nd⟩
    refine ⟨hcyc, ?_⟩
    intro v
    have htail_sup : c.tail.support = c.support.tail := by
      rw [SimpleGraph.Walk.tail, SimpleGraph.Walk.drop_support_eq_support_drop_min,
        min_eq_left (by omega : 1 ≤ c.length)]
      simp
    rw [htail_sup, htail]
    have hperm : (t ++ [x]).Perm (x :: t) := List.perm_append_singleton x t
    have huniv : (x :: t).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hlen])
    have hv : v ∈ t ++ [x] := hperm.symm.subset (List.mem_toFinset.mp (by rw [huniv]; exact Finset.mem_univ v))
    exact List.count_eq_one_of_mem (hperm.nodup_iff.mpr hnd) hv

private lemma cayley_adj_of_mul {G : Type} [Group G] {S : Set G} {a t : G}
    (ht : t ≠ 1) (htS : t ∈ S) : (cayley S).Adj a (a * t) := by
  simp only [cayley, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ht (mul_left_cancel (a := a) (by simpa using h.symm)), Or.inl ?_⟩
  simpa using htS

private lemma cayley_adj_of_mul_inv {G : Type} [Group G] {S : Set G} {a t : G}
    (ht : t ≠ 1) (htS : t ∈ S) : (cayley S).Adj (a * t) a :=
  (cayley_adj_of_mul ht htS).symm

-- Case 1: x, y in S with orderOf x = m, |G| = 2*m, y not in zpowers x, y * x * y⁻¹ = x⁻¹.
private lemma ham_of_dihedral_pair {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} {m : ℕ} (hm : 3 ≤ m) (hcard : Fintype.card G = 2 * m)
    {x y : G} (hxS : x ∈ S) (hyS : y ∈ S)
    (hord : orderOf x = m) (hy_notin : y ∉ Subgroup.zpowers x)
    (hconj : y * x * y⁻¹ = x⁻¹) :
    (cayley S).IsHamiltonian := by
  have hx1 : x ≠ 1 := by intro h; rw [h, orderOf_one] at hord; omega
  have hy1 : y ≠ 1 := fun h => hy_notin (h ▸ Subgroup.one_mem _)
  have hyx : y * x = x⁻¹ * y := by
    calc y * x = y * x * y⁻¹ * y := by group
      _ = x⁻¹ * y := by rw [hconj]
  have hy_pow : ∀ k : ℕ, y * x ^ k = (x ^ k)⁻¹ * y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc y * x ^ (k + 1) = (y * x ^ k) * x := by rw [pow_succ, mul_assoc]
        _ = (x ^ k)⁻¹ * (y * x) := by rw [ih, mul_assoc]
        _ = (x ^ k)⁻¹ * (x⁻¹ * y) := by rw [hyx]
        _ = (x ^ (k + 1))⁻¹ * y := by rw [pow_succ', mul_inv_rev, mul_assoc]
  let L1 : List G := (List.range m).map (fun k => x ^ k)
  let L2 : List G := (List.range m).map (fun k => x ^ (m - 1) * y * x ^ k)
  let L : List G := L1 ++ L2
  have hlen : L.length = Fintype.card G := by simp [L, L1, L2, hcard]; omega
  have hpow_inj : ∀ {a b : ℕ}, a < m → b < m → x ^ a = x ^ b → a = b := by
    intro a b ha hb hab
    have hmod := pow_eq_pow_iff_modEq.mp hab
    rw [hord] at hmod
    change a % m = b % m at hmod
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact hmod
  have hL1_nd : L1.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    exact hpow_inj (List.mem_range.mp ha) (List.mem_range.mp hb) hab
  have hL2_nd : L2.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    exact hpow_inj (List.mem_range.mp ha) (List.mem_range.mp hb) (mul_left_cancel hab)
  have hdisj : ∀ a ∈ L1, ∀ b ∈ L2, a ≠ b := by
    intro a ha b hb heq
    subst heq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hb
    apply hy_notin
    have h1 : y = (x ^ (m - 1))⁻¹ * x ^ i * (x ^ j)⁻¹ := by
      calc y = (x ^ (m - 1))⁻¹ * (x ^ (m - 1) * y * x ^ j) * (x ^ j)⁻¹ := by group
        _ = (x ^ (m - 1))⁻¹ * x ^ i * (x ^ j)⁻¹ := by rw [hj]
    rw [h1]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
  have hnd : L.Nodup := List.nodup_append.mpr ⟨hL1_nd, hL2_nd, hdisj⟩
  have hstep : ∀ (i : ℕ) (h : i + 1 < L.length), (cayley S).Adj L[i] L[i + 1] := by
    intro i hi
    have hL1_len : L1.length = m := by simp [L1]
    by_cases h1 : i + 1 < m
    · dsimp only [L]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      simp only [L1, List.getElem_map, List.getElem_range]
      rw [pow_succ]
      exact cayley_adj_of_mul hx1 hxS
    · by_cases h2 : i + 1 = m
      · dsimp only [L]
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [L1, L2, List.getElem_map, List.getElem_range, hL1_len]
        have hi_eq : i = m - 1 := by omega
        have hz_eq : i + 1 - m = 0 := by omega
        rw [hz_eq, hi_eq, pow_zero, mul_one]
        exact cayley_adj_of_mul hy1 hyS
      · dsimp only [L]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [L2, List.getElem_map, List.getElem_range, hL1_len]
        have hidx : i + 1 - m = (i - m) + 1 := by omega
        rw [hidx, pow_succ, ← mul_assoc]
        exact cayley_adj_of_mul hx1 hxS
  have hclose : (cayley S).Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
    have hL1_len : L1.length = m := by simp [L1]
    have hlen_app : (L1 ++ L2).length = 2 * m := by simp [L1, L2]; omega
    dsimp only [L]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp only [L1, L2, List.getElem_map, List.getElem_range, hL1_len]
    have hlast : (L1 ++ L2).length - 1 - m = m - 1 := by omega
    rw [hlast, pow_zero]
    have hval : x ^ (m - 1) * y * x ^ (m - 1) = y := by
      rw [mul_assoc, hy_pow (m - 1), ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hval]
    simpa using cayley_adj_of_mul_inv (a := (1 : G)) hy1 hyS
  exact isHamiltonian_of_cycle_list (cayley S) L hlen (by omega) hnd hstep hclose

-- Case 2: x, y in S of order 2 with orderOf (x * y) = m and |G| = 2*m.
private lemma ham_of_two_involutions {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} {m : ℕ} (hm : 3 ≤ m) (hcard : Fintype.card G = 2 * m)
    {x y : G} (hxS : x ∈ S) (hyS : y ∈ S)
    (hx2 : x * x = 1) (hy2 : y * y = 1) (hnc : x * y ≠ y * x)
    (hord : orderOf (x * y) = m) :
    (cayley S).IsHamiltonian := by
  have hx1 : x ≠ 1 := by intro h; rw [h, one_mul, mul_one] at hnc; exact hnc rfl
  have hy1 : y ≠ 1 := by intro h; rw [h, one_mul, mul_one] at hnc; exact hnc rfl
  let r := x * y
  have hx_notin : x ∉ Subgroup.zpowers r := by
    intro hxH
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxH
    have hcomm_xr : x * r = r * x := by rw [← hk]; exact Commute.zpow_left rfl k
    have : x * (x * y) = (x * y) * x := hcomm_xr
    have : y = x * y * x := by
      calc y = (x * x) * y := by rw [hx2, one_mul]
        _ = x * (x * y) := by rw [mul_assoc]
        _ = x * y * x := this
    have : y * x = x * y := by
      calc y * x = (x * y * x) * x := by rw [← this]
        _ = x * y * (x * x) := by rw [mul_assoc]
        _ = x * y := by rw [hx2, mul_one]
    exact hnc this.symm
  let L : List G := (List.range (2 * m)).map fun k =>
    if k % 2 = 0 then r ^ (k / 2) else r ^ (k / 2) * x
  have hlen : L.length = Fintype.card G := by simp [L, hcard]
  have hpow_inj : ∀ {a b : ℕ}, a < m → b < m → r ^ a = r ^ b → a = b := by
    intro a b ha hb hab
    have hmod := pow_eq_pow_iff_modEq.mp hab
    rw [hord] at hmod
    change a % m = b % m at hmod
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact hmod
  have hnd : L.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have ha' : a < 2 * m := List.mem_range.mp ha
    have hb' : b < 2 * m := List.mem_range.mp hb
    by_cases hap : a % 2 = 0 <;> by_cases hbp : b % 2 = 0
    · simp only [hap, hbp, ↓reduceIte] at hab
      have := hpow_inj (by omega) (by omega) hab; omega
    · simp only [hap, hbp, ↓reduceIte] at hab
      exfalso; apply hx_notin
      have : x = (r ^ (b / 2))⁻¹ * r ^ (a / 2) := by
        calc x = (r ^ (b / 2))⁻¹ * (r ^ (b / 2) * x) := by group
          _ = (r ^ (b / 2))⁻¹ * r ^ (a / 2) := by rw [← hab]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _)
    · simp only [hap, hbp, ↓reduceIte] at hab
      exfalso; apply hx_notin
      have : x = (r ^ (a / 2))⁻¹ * r ^ (b / 2) := by
        calc x = (r ^ (a / 2))⁻¹ * (r ^ (a / 2) * x) := by group
          _ = (r ^ (a / 2))⁻¹ * r ^ (b / 2) := by rw [hab]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _)
    · simp only [hap, hbp, ↓reduceIte] at hab
      have := hpow_inj (by omega) (by omega) (mul_right_cancel hab); omega
  have hstep : ∀ (i : ℕ) (h : i + 1 < L.length), (cayley S).Adj L[i] L[i + 1] := by
    intro i hi
    simp only [L, List.getElem_map, List.getElem_range]
    by_cases hip : i % 2 = 0
    · have hip1 : ¬ (i + 1) % 2 = 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      simp only [hip, hip1, ↓reduceIte, hdiv]
      exact cayley_adj_of_mul hx1 hxS
    · have hip1 : (i + 1) % 2 = 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
      simp only [hip, hip1, ↓reduceIte, hdiv, pow_succ, r, ← mul_assoc]
      exact cayley_adj_of_mul hy1 hyS
  have hclose : (cayley S).Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
    simp only [L, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    have hp1 : ¬ (2 * m - 1) % 2 = 0 := by omega
    have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
    simp only [hp1, ↓reduceIte, hdiv, Nat.zero_mod, Nat.zero_div, pow_zero]
    have hmul : r ^ (m - 1) * x * y = 1 := by
      rw [mul_assoc, show x * y = r from rfl, ← pow_succ, show m - 1 + 1 = m by omega, ← hord]
      exact pow_orderOf_eq_one r
    have h := cayley_adj_of_mul (a := r ^ (m - 1) * x) hy1 hyS
    rwa [hmul] at h
  exact isHamiltonian_of_cycle_list (cayley S) L hlen (by omega) hnd hstep hclose

-- Any group of order p^2 (p prime) is commutative.
private lemma comm_of_card_sq {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card G = p ^ 2) : ∀ a b : G, a * b = b * a := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hcard])
  have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; have := hp.two_le; nlinarith)
  have hzc : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have hcard_z : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hzc
  have hlag := Subgroup.card_mul_index (Subgroup.center G)
  rw [Nat.card_eq_fintype_card (α := G), hcard] at hlag
  have hidx_dvd : (Subgroup.center G).index ∣ p ^ 2 := ⟨Nat.card (Subgroup.center G), by rw [mul_comm]; exact hlag.symm⟩
  have hidx_ne_p2 : (Subgroup.center G).index ≠ p ^ 2 := by
    intro h; rw [h] at hlag
    have : Nat.card (Subgroup.center G) = 1 := by
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      nlinarith
    omega
  have hidx_1_or_p : (Subgroup.center G).index = 1 ∨ (Subgroup.center G).index = p := by
    rcases (Nat.dvd_prime_pow hp).mp hidx_dvd with ⟨k, hk, hkeq⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl (by simpa using hkeq)
    · exact Or.inr (by simpa using hkeq)
    · exact absurd hkeq hidx_ne_p2
  rcases hidx_1_or_p with h1 | hp_idx
  · have htop : Subgroup.center G = ⊤ := Subgroup.index_eq_one.mp h1
    intro a b
    have ha : a ∈ Subgroup.center G := by rw [htop]; trivial
    exact (Subgroup.mem_center_iff.mp ha b).symm
  · have hqcard : Nat.card (G ⧸ Subgroup.center G) = p := by
      rw [← Subgroup.index_eq_card, hp_idx]
    haveI : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hqcard
    obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := G ⧸ Subgroup.center G)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g0
    intro a b
    obtain ⟨ka, hka⟩ := hg0 (QuotientGroup.mk a)
    obtain ⟨kb, hkb⟩ := hg0 (QuotientGroup.mk b)
    have hza : g ^ (-ka) * a ∈ Subgroup.center G := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, ← hka, ← zpow_add]
      simp
    have hzb : g ^ (-kb) * b ∈ Subgroup.center G := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, ← hkb, ← zpow_add]
      simp
    set za := g ^ (-ka) * a
    set zb := g ^ (-kb) * b
    have ha_eq : a = g ^ ka * za := by simp [za]
    have hb_eq : b = g ^ kb * zb := by simp [zb]
    have hcomm_za : ∀ u : G, za * u = u * za := fun u => (Subgroup.mem_center_iff.mp hza u).symm
    have hcomm_zb : ∀ u : G, zb * u = u * zb := fun u => (Subgroup.mem_center_iff.mp hzb u).symm
    have h1 : za * g ^ kb = g ^ kb * za := hcomm_za (g ^ kb)
    have h2 : zb * g ^ ka = g ^ ka * zb := hcomm_zb (g ^ ka)
    have h3 : za * zb = zb * za := hcomm_za zb
    calc a * b = (g ^ ka * za) * (g ^ kb * zb) := by rw [ha_eq, hb_eq]
      _ = g ^ ka * (za * g ^ kb) * zb := by simp only [mul_assoc]
      _ = g ^ ka * (g ^ kb * za) * zb := by rw [h1]
      _ = (g ^ ka * g ^ kb) * (za * zb) := by simp only [mul_assoc]
      _ = (g ^ kb * g ^ ka) * (zb * za) := by rw [← zpow_add, add_comm ka kb, zpow_add, h3]
      _ = g ^ kb * (g ^ ka * zb) * za := by simp only [mul_assoc]
      _ = g ^ kb * (zb * g ^ ka) * za := by rw [h2]
      _ = (g ^ kb * zb) * (g ^ ka * za) := by simp only [mul_assoc]
      _ = b * a := by rw [ha_eq, hb_eq]

end OMA.P_Cayley_Le10

theorem OMA.solution :
    OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1_H2_R1.H1 := by
  intro G _ _ _ hle hge hnp hna S hgen hord_lt
  classical
  -- Step 1: |G| ∈ {6, 8, 10}, so |G| = 2 * m with m ∈ {3, 4, 5}.
  have hm_ex : ∃ m : ℕ, (m = 3 ∨ m = 4 ∨ m = 5) ∧ Fintype.card G = 2 * m := by
    have hcases : Fintype.card G = 4 ∨ Fintype.card G = 5 ∨ Fintype.card G = 6 ∨
        Fintype.card G = 7 ∨ Fintype.card G = 8 ∨ Fintype.card G = 9 ∨ Fintype.card G = 10 := by omega
    rcases hcases with h | h | h | h | h | h | h
    · exfalso; obtain ⟨a, b, hab⟩ := hna
      exact hab (OMA.P_Cayley_Le10.comm_of_card_sq Nat.prime_two h a b)
    · exfalso; rw [h] at hnp; exact hnp (by decide)
    · exact ⟨3, Or.inl rfl, h⟩
    · exfalso; rw [h] at hnp; exact hnp (by decide)
    · exact ⟨4, Or.inr (Or.inl rfl), h⟩
    · exfalso; obtain ⟨a, b, hab⟩ := hna
      exact hab (OMA.P_Cayley_Le10.comm_of_card_sq (by decide : Nat.Prime 3) h a b)
    · exact ⟨5, Or.inr (Or.inr rfl), h⟩
  obtain ⟨m, hm345, hcard⟩ := hm_ex
  -- Step 2: There exist non-commuting x, y ∈ S!
  have hxy_ex : ∃ x ∈ S, ∃ y ∈ S, x * y ≠ y * x := by
    by_contra hall
    push_neg at hall
    obtain ⟨a, b, hab⟩ := hna
    have hcomm_all : ∀ u ∈ Subgroup.closure S, ∀ v ∈ Subgroup.closure S, u * v = v * u := by
      have hcomm_s : ∀ s ∈ S, ∀ v ∈ Subgroup.closure S, s * v = v * s := by
        intro s hs v hv
        induction hv using Subgroup.closure_induction with
        | mem t ht => exact hall s hs t ht
        | one => simp
        | mul u w _ _ ihu ihw =>
          calc s * (u * w) = (s * u) * w := by rw [mul_assoc]
            _ = (u * s) * w := by rw [ihu]
            _ = u * (s * w) := by rw [mul_assoc]
            _ = u * (w * s) := by rw [ihw]
            _ = (u * w) * s := by rw [mul_assoc]
        | inv u _ ihu =>
          calc s * u⁻¹ = u⁻¹ * (u * s) * u⁻¹ := by group
            _ = u⁻¹ * (s * u) * u⁻¹ := by rw [ihu]
            _ = u⁻¹ * s := by group
      intro u hu
      induction hu using Subgroup.closure_induction with
      | mem s hs => exact hcomm_s s hs
      | one => intro v _; simp
      | mul u w _ _ ihu ihw =>
        intro v hv
        calc (u * w) * v = u * (w * v) := by rw [mul_assoc]
          _ = u * (v * w) := by rw [ihw v hv]
          _ = (u * v) * w := by rw [mul_assoc]
          _ = (v * u) * w := by rw [ihu v hv]
          _ = v * (u * w) := by rw [mul_assoc]
      | inv u _ ihu =>
        intro v hv
        calc u⁻¹ * v = u⁻¹ * (v * u) * u⁻¹ := by group
          _ = u⁻¹ * (u * v) * u⁻¹ := by rw [ihu v hv]
          _ = v * u⁻¹ := by group
    exact hab (hcomm_all a (by rw [hgen]; trivial) b (by rw [hgen]; trivial))
  obtain ⟨x, hxS, y, hyS, hxy_nc⟩ := hxy_ex
  -- Every non-identity element of G has order 2 or m (since G is non-abelian, no element has order 2*m)!
  have hord_2_or_m : ∀ g : G, g ≠ 1 → orderOf g = 2 ∨ orderOf g = m := by
    intro g hg1
    have hdvd : orderOf g ∣ 2 * m := by
      rw [← hcard, ← Nat.card_eq_fintype_card]; exact orderOf_dvd_natCard g
    have hpos : 0 < orderOf g := orderOf_pos g
    have hne1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
    have hne2m : orderOf g ≠ 2 * m := by
      intro h2m
      -- G would be cyclic, hence abelian!
      have hcard_zp : Nat.card (Subgroup.zpowers g) = Nat.card G := by
        rw [Nat.card_zpowers, h2m, Nat.card_eq_fintype_card, hcard]
      have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_zp
      obtain ⟨a, b, hab⟩ := hna
      obtain ⟨ka, rfl⟩ := Subgroup.mem_zpowers_iff.mp (show a ∈ Subgroup.zpowers g by rw [htop]; trivial)
      obtain ⟨kb, rfl⟩ := Subgroup.mem_zpowers_iff.mp (show b ∈ Subgroup.zpowers g by rw [htop]; trivial)
      exact hab (by rw [← zpow_add, add_comm, zpow_add])
    rcases hm345 with rfl | rfl | rfl
    · have : orderOf g ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : orderOf g <;> simp_all
    · have : orderOf g ≤ 8 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : orderOf g <;> simp_all
    · have : orderOf g ≤ 10 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : orderOf g <;> simp_all
  -- Helper: if u, v ∈ S don't commute and orderOf u = m, then v * u * v⁻¹ = u⁻¹, hence Hamiltonian!
  have handle_order_m : ∀ u v : G, u ∈ S → v ∈ S → u * v ≠ v * u → orderOf u = m →
      (cayley S).IsHamiltonian := by
    intro u v huS hvS huv_nc hordu
    have hv_notin : v ∉ Subgroup.zpowers u := by
      intro hvH
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hvH
      exact huv_nc (by rw [← hk]; exact Commute.zpow_right rfl k)
    have hidx2 : (Subgroup.zpowers u).index = 2 := by
      have hlag := Subgroup.card_mul_index (Subgroup.zpowers u)
      rw [Nat.card_zpowers, hordu, Nat.card_eq_fintype_card, hcard] at hlag
      have hm_pos : 0 < m := by omega
      nlinarith
    haveI hnorm : (Subgroup.zpowers u).Normal := Subgroup.normal_of_index_eq_two hidx2
    have hconj_mem : v * u * v⁻¹ ∈ Subgroup.zpowers u := hnorm.conj_mem u (Subgroup.mem_zpowers u) v
    -- Write v * u * v⁻¹ = u ^ k with 0 ≤ k < m
    obtain ⟨k0, hk0⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
    have hnat_k : ∃ k : ℕ, k < m ∧ v * u * v⁻¹ = u ^ k := by
      refine ⟨(k0 % (m : ℤ)).toNat, ?_, ?_⟩
      · have hm_pos : (0 : ℤ) < m := by omega
        have h1 : 0 ≤ k0 % (m : ℤ) := Int.emod_nonneg k0 (by omega)
        have h2 : k0 % (m : ℤ) < m := Int.emod_lt_of_pos k0 hm_pos
        omega
      · rw [← hk0, ← zpow_natCast]
        have hm_pos : (0 : ℤ) < m := by omega
        have h1 : 0 ≤ k0 % (m : ℤ) := Int.emod_nonneg k0 (by omega)
        rw [Int.toNat_of_nonneg h1]
        have hdiv : k0 = m * (k0 / m) + k0 % m := (Int.mul_ediv_add_emod k0 m).symm
        conv_lhs => rw [hdiv]
        rw [zpow_add, zpow_mul, zpow_natCast, ← hordu, pow_orderOf_eq_one, one_zpow, one_mul]
    obtain ⟨k, hkm, hk_eq⟩ := hnat_k
    -- Since index = 2, v^2 ∈ zpowers u, so v^2 commutes with u, hence u^(k^2) = u!
    have hv2_mem : v * v ∈ Subgroup.zpowers u := by
      have hqcard : Fintype.card (G ⧸ Subgroup.zpowers u) = 2 := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx2]
      have hsq : (QuotientGroup.mk v : G ⧸ Subgroup.zpowers u) ^ 2 = 1 := by
        rw [← hqcard]; exact pow_card_eq_one
      rw [sq, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at hsq
      exact hsq
    have hv2_comm : v * v * u = u * (v * v) := by
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hv2_mem
      rw [← ht]; exact Commute.zpow_left rfl t
    have hconj2 : v * (v * u * v⁻¹) * v⁻¹ = u := by
      calc v * (v * u * v⁻¹) * v⁻¹ = (v * v * u) * (v * v)⁻¹ := by group
        _ = (u * (v * v)) * (v * v)⁻¹ := by rw [hv2_comm]
        _ = u := by group
    have hconj_pow : ∀ n : ℕ, v * u ^ n * v⁻¹ = (v * u * v⁻¹) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc v * u ^ (n + 1) * v⁻¹ = (v * u ^ n * v⁻¹) * (v * u * v⁻¹) := by rw [pow_succ]; group
          _ = (v * u * v⁻¹) ^ (n + 1) := by rw [ih, pow_succ]
    have huk2 : u ^ (k * k) = u := by
      calc u ^ (k * k) = (u ^ k) ^ k := by rw [pow_mul]
        _ = (v * u * v⁻¹) ^ k := by rw [← hk_eq]
        _ = v * u ^ k * v⁻¹ := (hconj_pow k).symm
        _ = v * (v * u * v⁻¹) * v⁻¹ := by rw [← hk_eq]
        _ = u := hconj2
    have hmod : (k * k) % m = 1 % m := by
      have h1 : u ^ (k * k) = u ^ 1 := by simpa using huk2
      have := pow_eq_pow_iff_modEq.mp h1
      rw [hordu] at this
      exact this
    have hk_ne1 : k ≠ 1 := by
      intro h1; subst h1; simp only [pow_one] at hk_eq
      have hcomm : u * v = v * u := by
        calc u * v = (v * u * v⁻¹) * v := congrArg (· * v) hk_eq.symm
          _ = v * u := by group
      exact huv_nc hcomm
    have hkm1 : k = m - 1 := by
      rcases hm345 with rfl | rfl | rfl <;> interval_cases k <;> simp_all
    have hconj_inv : v * u * v⁻¹ = u⁻¹ := by
      rw [hk_eq, hkm1]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, show m - 1 + 1 = m by omega, ← hordu]
      exact pow_orderOf_eq_one u
    exact OMA.P_Cayley_Le10.ham_of_dihedral_pair (by omega) hcard huS hvS hordu hv_notin hconj_inv
  have hx1 : x ≠ 1 := by intro h; rw [h, one_mul, mul_one] at hxy_nc; exact hxy_nc rfl
  have hy1 : y ≠ 1 := by intro h; rw [h, one_mul, mul_one] at hxy_nc; exact hxy_nc rfl
  rcases hord_2_or_m x hx1 with hx2 | hxm
  · rcases hord_2_or_m y hy1 with hy2 | hym
    · -- Both x, y have order 2!
      have hxx : x * x = 1 := by simpa [sq] using (show x ^ 2 = 1 by rw [← hx2]; exact pow_orderOf_eq_one x)
      have hyy : y * y = 1 := by simpa [sq] using (show y ^ 2 = 1 by rw [← hy2]; exact pow_orderOf_eq_one y)
      have hxy1 : x * y ≠ 1 := by
        intro h
        have hyx : y = x := by
          calc y = x * (x * y) := by rw [← mul_assoc, hxx, one_mul]
            _ = x := by rw [h, mul_one]
        subst hyx; exact hxy_nc rfl
      have hxy_ne2 : orderOf (x * y) ≠ 2 := by
        intro h2
        have hsq : (x * y) * (x * y) = 1 := by
          simpa [sq] using (show (x * y) ^ 2 = 1 by rw [← h2]; exact pow_orderOf_eq_one (x * y))
        have : x * y = y * x := by
          calc x * y = (x * y) * ((x * y) * (x * y))⁻¹ := by rw [hsq, inv_one, mul_one]
            _ = (x * y)⁻¹ := by group
            _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
            _ = y * x := by
              rw [show y⁻¹ = y from inv_eq_of_mul_eq_one_right hyy,
                  show x⁻¹ = x from inv_eq_of_mul_eq_one_right hxx]
        exact hxy_nc this
      have hord_xy : orderOf (x * y) = m := by
        rcases hord_2_or_m (x * y) hxy1 with h2 | hm'
        · exact absurd h2 hxy_ne2
        · exact hm'
      exact OMA.P_Cayley_Le10.ham_of_two_involutions (by omega) hcard hxS hyS hxx hyy hxy_nc hord_xy
    · exact handle_order_m y x hyS hxS hxy_nc.symm hym
  · exact handle_order_m x y hxS hyS hxy_nc hxm
