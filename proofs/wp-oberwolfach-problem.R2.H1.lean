import OMAReductions.R_wp_oberwolfach_problem_R2

-- Step wp-oberwolfach-problem.R2.H1: hypothesis H1 of reduction wp-oberwolfach-problem.R2
-- Credit: @bdolan02
-- Classical theorem credit: Walecki (É. Lucas, Récréations Mathématiques, Vol. II, 1892;
--   B. Alspach, "The Wonderful Walecki Construction", Bull. ICA 52, 2008)
-- Statement credit: @Dugongue (statements/wp-oberwolfach-problem.lean)
-- Reduction credit: @zxcipo753 (reductions/wp-oberwolfach-problem.R2.lean, PR #287568)
-- H1 := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
--     5 ≤ n → Odd n → G.Connected → (∀ v, G.degree v = 2) →
--       ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
--         ∀ u v : Fin n, u ≠ v → ∃! i : Fin m, G.Adj ((σ i).symm u) ((σ i).symm v)

section CycleIso

private lemma adj_eq_or_eq_of_deg_two {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 2) {x a b c : Fin n}
    (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b) (hc : G.Adj x c) :
    c = a ∨ c = b := by
  have hsub : ({a, b} : Finset (Fin n)) ⊆ G.neighborFinset x := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact ha
    · exact hb
  have hcard : (G.neighborFinset x).card ≤ ({a, b} : Finset (Fin n)).card := by
    rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
  have heq : ({a, b} : Finset (Fin n)) = G.neighborFinset x :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : c ∈ ({a, b} : Finset (Fin n)) := by
    rw [heq, SimpleGraph.mem_neighborFinset]
    exact hc
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private noncomputable def nextNbr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (prev cur : Fin n) : Fin n :=
  if h : ((G.neighborFinset cur).erase prev).Nonempty then h.choose else cur

private lemma nextNbr_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 2) {prev cur : Fin n} (hadj : G.Adj prev cur) :
    G.Adj cur (nextNbr G prev cur) ∧ nextNbr G prev cur ≠ prev := by
  have hmem : prev ∈ G.neighborFinset cur :=
    (SimpleGraph.mem_neighborFinset G cur prev).mpr hadj.symm
  have hcard : ((G.neighborFinset cur).erase prev).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hdeg cur]
  have hne : ((G.neighborFinset cur).erase prev).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hchoose : nextNbr G prev cur ∈ (G.neighborFinset cur).erase prev := by
    simp only [nextNbr, dif_pos hne]
    exact hne.choose_spec
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hchoose
  exact ⟨hchoose.2, hchoose.1⟩

private lemma connected_two_regular_cycle_perm {n : ℕ} (hn : 5 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v = 2) :
    ∃ e : Equiv.Perm (Fin n),
      ∀ x y : Fin n, G.Adj (e x) (e y) ↔
        (x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  have hne0 : (G.neighborFinset v0).Nonempty := by
    apply Finset.card_pos.mp
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg v0]
    omega
  let v1 : Fin n := hne0.choose
  have hv01 : G.Adj v0 v1 := (SimpleGraph.mem_neighborFinset G v0 v1).mp hne0.choose_spec
  let seq : ℕ → Fin n × Fin n :=
    Nat.rec (v0, v1) (fun _ p => (p.2, nextNbr G p.1 p.2))
  let f : ℕ → Fin n := fun k => (seq k).1
  have hf_step : ∀ k, f (k + 2) = nextNbr G (f k) (f (k + 1)) := fun _ => rfl
  have h_adj : ∀ k, G.Adj (f k) (f (k + 1)) := by
    intro k
    induction k with
    | zero => exact hv01
    | succ k ih =>
      rw [hf_step k]
      exact (nextNbr_spec hdeg ih).1
  have h_nb : ∀ k, f (k + 2) ≠ f k := by
    intro k
    rw [hf_step k]
    exact (nextNbr_spec hdeg (h_adj k)).2
  have hex_rep : ∃ j : ℕ, 0 < j ∧ ∃ i < j, f i = f j := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨b, by omega, a, h, heq⟩
    · exact ⟨a, by omega, b, h, heq.symm⟩
  let p : ℕ := Nat.find hex_rep
  have hp_spec : 0 < p ∧ ∃ i < p, f i = f p := Nat.find_spec hex_rep
  have hp_min : ∀ j < p, 0 < j → ∀ i < j, f i ≠ f j := by
    intro j hjp hj i hij heq
    exact Nat.find_min hex_rep hjp ⟨hj, i, hij, heq⟩
  have hinj_lt : ∀ a < p, ∀ b < p, f a = f b → a = b := by
    intro a ha b hb heq
    rcases lt_trichotomy a b with h | h | h
    · exact absurd heq (hp_min b hb (by omega) a h)
    · exact h
    · exact absurd heq.symm (hp_min a ha (by omega) b h)
  have hfp : f p = f 0 := by
    obtain ⟨i, hip, hfi⟩ := hp_spec.2
    by_cases hi0 : i = 0
    · rw [← hfi, hi0]
    · have hi_pos : 0 < i := by omega
      have ha1 : G.Adj (f i) (f (i - 1)) := by
        have := (h_adj (i - 1)).symm
        rwa [show i - 1 + 1 = i by omega] at this
      have ha2 : G.Adj (f i) (f (i + 1)) := h_adj i
      have hne12 : f (i - 1) ≠ f (i + 1) := by
        have := h_nb (i - 1)
        rw [show i - 1 + 2 = i + 1 by omega] at this
        exact this.symm
      have ha3 : G.Adj (f i) (f (p - 1)) := by
        rw [hfi]
        have := (h_adj (p - 1)).symm
        rwa [show p - 1 + 1 = p by omega] at this
      rcases adj_eq_or_eq_of_deg_two hdeg ha1 ha2 hne12 ha3 with h1 | h2
      · exfalso
        exact hp_min (p - 1) (by omega) (by omega) (i - 1) (by omega) h1.symm
      · exfalso
        by_cases hlt : i + 1 < p - 1
        · exact hp_min (p - 1) (by omega) (by omega) (i + 1) hlt h2.symm
        · by_cases heq : i + 1 = p - 1
          · have hp2 : p = i + 2 := by omega
            rw [hp2] at hfi
            exact h_nb i hfi.symm
          · have hp1 : p = i + 1 := by omega
            rw [hp1] at hfi
            exact (h_adj i).ne hfi
  have hp3 : 3 ≤ p := by
    by_contra h
    have hp_cases : p = 1 ∨ p = 2 := by omega
    rcases hp_cases with hp1 | hp2
    · rw [hp1] at hfp
      exact (h_adj 0).ne hfp.symm
    · rw [hp2] at hfp
      exact h_nb 0 hfp
  let S : Finset (Fin n) := (Finset.range p).image f
  have hS_closed : ∀ u ∈ S, ∀ w : Fin n, G.Adj u w → w ∈ S := by
    intro u hu w huw
    rw [Finset.mem_image] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    rw [Finset.mem_range] at ht
    by_cases ht0 : t = 0
    · subst ht0
      have ha1 : G.Adj (f 0) (f 1) := h_adj 0
      have ha2 : G.Adj (f 0) (f (p - 1)) := by
        rw [← hfp]
        have := (h_adj (p - 1)).symm
        rwa [show p - 1 + 1 = p by omega] at this
      have hne12 : f 1 ≠ f (p - 1) :=
        fun h => by have := hinj_lt 1 (by omega) (p - 1) (by omega) h; omega
      rcases adj_eq_or_eq_of_deg_two hdeg ha1 ha2 hne12 huw with rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have ha1 : G.Adj (f t) (f (t - 1)) := by
        have := (h_adj (t - 1)).symm
        rwa [show t - 1 + 1 = t by omega] at this
      have ha2 : G.Adj (f t) (f (t + 1)) := h_adj t
      have hne12 : f (t - 1) ≠ f (t + 1) := by
        have := h_nb (t - 1)
        rw [show t - 1 + 2 = t + 1 by omega] at this
        exact this.symm
      rcases adj_eq_or_eq_of_deg_two hdeg ha1 ha2 hne12 huw with rfl | rfl
      · exact Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases htp : t + 1 < p
        · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr htp, rfl⟩
        · have heq : t + 1 = p := by omega
          rw [heq, hfp]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hS_univ : S = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro v
    obtain ⟨W⟩ := hconn (f 0) v
    have h0S : f 0 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have walk_mem : ∀ {a b : Fin n}, G.Walk a b → a ∈ S → b ∈ S := by
      intro a b W
      induction W with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hS_closed _ ha _ hadj)
    exact walk_mem W h0S
  have hp_eq_n : p = n := by
    have hinjOn : Set.InjOn f (Finset.range p : Set ℕ) := by
      intro a ha b hb heq
      exact hinj_lt a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) heq
    have hcard : S.card = p := by
      rw [Finset.card_image_of_injOn hinjOn, Finset.card_range]
    rw [hS_univ, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have hfn : f n = f 0 := (congrArg f hp_eq_n).symm.trans hfp
  have h_bij : Function.Bijective (fun x : Fin n => f x.val) := by
    rw [← Finite.injective_iff_bijective]
    intro x y heq
    exact Fin.ext (hinj_lt x.val (by omega) y.val (by omega) heq)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective (fun x : Fin n => f x.val) h_bij
  have hfwd : ∀ x y : Fin n, (x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val →
      G.Adj (e x) (e y) := by
    have hstep : ∀ x y : Fin n, (x.val + 1) % n = y.val → G.Adj (e x) (e y) := by
      intro x y hxy
      change G.Adj (f x.val) (f y.val)
      by_cases hx : x.val + 1 < n
      · have hy : y.val = x.val + 1 := by rw [← hxy, Nat.mod_eq_of_lt hx]
        rw [hy]
        exact h_adj x.val
      · have hx' : x.val + 1 = n := by omega
        have hy : y.val = 0 := by rw [← hxy, hx', Nat.mod_self]
        rw [hy, ← hfn]
        have hadj' := h_adj x.val
        rwa [hx'] at hadj'
    intro x y h
    rcases h with h | h
    · exact hstep x y h
    · exact (hstep y x h).symm
  refine ⟨e, fun x y => ⟨?_, hfwd x y⟩⟩
  intro hadj
  let x1 : Fin n := if h : x.val + 1 < n then ⟨x.val + 1, h⟩ else ⟨0, by omega⟩
  let x2 : Fin n := if h : 0 < x.val then ⟨x.val - 1, by omega⟩ else ⟨n - 1, by omega⟩
  have hx1 : G.Adj (e x) (e x1) := hfwd x x1 (Or.inl (by
    dsimp [x1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hx' : x.val + 1 = n := by omega
      rw [hx', Nat.mod_self]))
  have hx2 : G.Adj (e x) (e x2) := hfwd x x2 (Or.inr (by
    dsimp [x2]
    split_ifs with h
    · have hsub : x.val - 1 + 1 = x.val := by omega
      rw [hsub, Nat.mod_eq_of_lt x.isLt]
    · have hsub : n - 1 + 1 = n := by omega
      rw [hsub, Nat.mod_self]
      omega))
  have hne12 : e x1 ≠ e x2 := by
    intro heq
    have hval := congrArg Fin.val (e.injective heq)
    dsimp [x1, x2] at hval
    split_ifs at hval <;> dsimp only at hval <;> omega
  rcases adj_eq_or_eq_of_deg_two hdeg hx1 hx2 hne12 hadj with hy1 | hy2
  · left
    have hval := congrArg Fin.val (e.injective hy1)
    dsimp [x1] at hval
    split_ifs at hval with h
    · rw [Nat.mod_eq_of_lt h]
      exact hval.symm
    · have hx' : x.val + 1 = n := by omega
      rw [hx', Nat.mod_self]
      exact hval.symm
  · right
    have hval := congrArg Fin.val (e.injective hy2)
    dsimp [x2] at hval
    split_ifs at hval with h
    · have hvy : y.val + 1 = x.val := by dsimp only at hval; omega
      rw [hvy, Nat.mod_eq_of_lt x.isLt]
    · have hvy : y.val + 1 = n := by dsimp only at hval; omega
      rw [hvy, Nat.mod_self]
      omega

end CycleIso

section Walecki

private def cAdj (n : ℕ) (a b : Fin n) : Prop :=
  a.val + 1 = b.val ∨ (a.val + 1 = n ∧ b.val = 0) ∨
  b.val + 1 = a.val ∨ (b.val + 1 = n ∧ a.val = 0)

private lemma cAdj_iff_mod {n : ℕ} (a b : Fin n) :
    ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val) ↔ cAdj n a b := by
  have hstep : ∀ x y : Fin n,
      (x.val + 1) % n = y.val ↔ x.val + 1 = y.val ∨ (x.val + 1 = n ∧ y.val = 0) := by
    intro x y
    by_cases hlt : x.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : x.val + 1 = n := by omega
      rw [heq, Nat.mod_self]; omega
  rw [hstep a b, hstep b a]
  unfold cAdj
  tauto

private def zigzag (m : ℕ) (t : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if t.val = 0 then ⟨2 * m, by omega⟩
  else if t.val % 2 = 0 then ⟨t.val / 2, by omega⟩
  else if t.val = 1 then ⟨0, by omega⟩
  else ⟨2 * m - (t.val - 1) / 2, by omega⟩

private def zigzagInv (m : ℕ) (x : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h1 : x.val = 2 * m then ⟨0, by omega⟩
  else if h2 : x.val = 0 then ⟨1, by omega⟩
  else if h3 : x.val ≤ m then ⟨2 * x.val, by omega⟩
  else ⟨2 * (2 * m - x.val) + 1, by omega⟩

private lemma zigzag_val (m : ℕ) (t : Fin (2 * m + 1)) :
    (zigzag m t).val =
      if t.val = 0 then 2 * m
      else if t.val % 2 = 0 then t.val / 2
      else if t.val = 1 then 0
      else 2 * m - (t.val - 1) / 2 := by
  unfold zigzag
  split_ifs <;> rfl

private lemma zigzagInv_val (m : ℕ) (x : Fin (2 * m + 1)) :
    (zigzagInv m x).val =
      if x.val = 2 * m then 0
      else if x.val = 0 then 1
      else if x.val ≤ m then 2 * x.val
      else 2 * (2 * m - x.val) + 1 := by
  unfold zigzagInv
  split_ifs <;> rfl

private def zigzagPerm (m : ℕ) : Equiv.Perm (Fin (2 * m + 1)) where
  toFun := zigzag m
  invFun := zigzagInv m
  left_inv t := by
    ext
    have ht : t.val < 2 * m + 1 := t.isLt
    have hz : (zigzag m t).val = 2 * m ∧ t.val = 0 ∨
        (zigzag m t).val = t.val / 2 ∧ t.val ≠ 0 ∧ t.val % 2 = 0 ∨
        (zigzag m t).val = 0 ∧ t.val = 1 ∨
        (zigzag m t).val = 2 * m - (t.val - 1) / 2 ∧ t.val ≠ 0 ∧ t.val % 2 ≠ 0 ∧ t.val ≠ 1 := by
      rw [zigzag_val]
      split_ifs
      · left; exact ⟨rfl, by omega⟩
      · right; left; exact ⟨rfl, by omega, by omega⟩
      · right; right; left; exact ⟨rfl, by omega⟩
      · right; right; right; exact ⟨rfl, by omega, by omega, by omega⟩
    rw [zigzagInv_val]
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rw [h1] <;> split_ifs <;> omega
  right_inv x := by
    ext
    have hx : x.val < 2 * m + 1 := x.isLt
    have hz : (zigzagInv m x).val = 0 ∧ x.val = 2 * m ∨
        (zigzagInv m x).val = 1 ∧ x.val = 0 ∧ m ≥ 1 ∨
        (zigzagInv m x).val = 2 * x.val ∧ 1 ≤ x.val ∧ x.val ≤ m ∨
        (zigzagInv m x).val = 2 * (2 * m - x.val) + 1 ∧ m < x.val ∧ x.val < 2 * m := by
      rw [zigzagInv_val]
      split_ifs
      · left; exact ⟨rfl, by omega⟩
      · right; left; exact ⟨rfl, by omega, by omega⟩
      · right; right; left; exact ⟨rfl, by omega, by omega⟩
      · right; right; right; exact ⟨rfl, by omega, by omega⟩
    rw [zigzag_val]
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h1, if_pos rfl]; omega
    · rw [h1, if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
    · rw [h1, if_neg (by omega), if_pos (by omega)]; omega
    · rw [h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

private def rotFun (m : ℕ) (i : Fin m) (x : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if x.val = 2 * m then ⟨2 * m, by omega⟩
  else if h : x.val + i.val < 2 * m then ⟨x.val + i.val, by omega⟩
  else ⟨x.val + i.val - 2 * m, by omega⟩

private def rotInv (m : ℕ) (i : Fin m) (x : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if x.val = 2 * m then ⟨2 * m, by omega⟩
  else if h : i.val ≤ x.val then ⟨x.val - i.val, by omega⟩
  else ⟨x.val + 2 * m - i.val, by omega⟩

private lemma rotFun_val (m : ℕ) (i : Fin m) (x : Fin (2 * m + 1)) :
    (rotFun m i x).val =
      if x.val = 2 * m then 2 * m
      else if x.val + i.val < 2 * m then x.val + i.val
      else x.val + i.val - 2 * m := by
  unfold rotFun
  split_ifs <;> rfl

private lemma rotInv_val (m : ℕ) (i : Fin m) (x : Fin (2 * m + 1)) :
    (rotInv m i x).val =
      if x.val = 2 * m then 2 * m
      else if i.val ≤ x.val then x.val - i.val
      else x.val + 2 * m - i.val := by
  unfold rotInv
  split_ifs <;> rfl

private def rotPerm (m : ℕ) (i : Fin m) : Equiv.Perm (Fin (2 * m + 1)) where
  toFun := rotFun m i
  invFun := rotInv m i
  left_inv x := by
    ext
    have hx : x.val < 2 * m + 1 := x.isLt
    have hi : i.val < m := i.isLt
    rw [rotInv_val, rotFun_val]
    split_ifs <;> omega
  right_inv x := by
    ext
    have hx : x.val < 2 * m + 1 := x.isLt
    have hi : i.val < m := i.isLt
    rw [rotFun_val, rotInv_val]
    split_ifs <;> omega

private lemma rotPerm_symm_val (m : ℕ) (i : Fin m) (u : Fin (2 * m + 1)) :
    ((rotPerm m i).symm u).val =
      if u.val = 2 * m then 2 * m
      else if i.val ≤ u.val then u.val - i.val
      else u.val + 2 * m - i.val :=
  rotInv_val m i u

private lemma zigzag_adj_iff (m : ℕ) (hm : 2 ≤ m) (x y : Fin (2 * m + 1)) (hxy : x ≠ y) :
    cAdj (2 * m + 1) (zigzagInv m x) (zigzagInv m y) ↔
      (x.val = 2 * m ∧ (y.val = 0 ∨ y.val = m)) ∨
      (y.val = 2 * m ∧ (x.val = 0 ∨ x.val = m)) ∨
      (x.val < 2 * m ∧ y.val < 2 * m ∧
        (x.val + y.val = 1 ∨ x.val + y.val = 2 * m ∨ x.val + y.val = 2 * m + 1)) := by
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hx : x.val < 2 * m + 1 := x.isLt
  have hy : y.val < 2 * m + 1 := y.isLt
  have hzx : (zigzagInv m x).val = 0 ∧ x.val = 2 * m ∨
      (zigzagInv m x).val = 1 ∧ x.val = 0 ∨
      (zigzagInv m x).val = 2 * x.val ∧ 1 ≤ x.val ∧ x.val ≤ m ∨
      (zigzagInv m x).val = 2 * (2 * m - x.val) + 1 ∧ m < x.val ∧ x.val < 2 * m := by
    rw [zigzagInv_val]
    split_ifs
    · left; exact ⟨rfl, by omega⟩
    · right; left; exact ⟨rfl, by omega⟩
    · right; right; left; exact ⟨rfl, by omega, by omega⟩
    · right; right; right; exact ⟨rfl, by omega, by omega⟩
  have hzy : (zigzagInv m y).val = 0 ∧ y.val = 2 * m ∨
      (zigzagInv m y).val = 1 ∧ y.val = 0 ∨
      (zigzagInv m y).val = 2 * y.val ∧ 1 ≤ y.val ∧ y.val ≤ m ∨
      (zigzagInv m y).val = 2 * (2 * m - y.val) + 1 ∧ m < y.val ∧ y.val < 2 * m := by
    rw [zigzagInv_val]
    split_ifs
    · left; exact ⟨rfl, by omega⟩
    · right; left; exact ⟨rfl, by omega⟩
    · right; right; left; exact ⟨rfl, by omega, by omega⟩
    · right; right; right; exact ⟨rfl, by omega, by omega⟩
  unfold cAdj
  constructor
  · rcases hzx with ⟨hax, hx'⟩ | ⟨hax, hx'⟩ | ⟨hax, hx1, hx2⟩ | ⟨hax, hx1, hx2⟩ <;>
    rcases hzy with ⟨hay, hy'⟩ | ⟨hay, hy'⟩ | ⟨hay, hy1, hy2⟩ | ⟨hay, hy1, hy2⟩ <;>
    rw [hax, hay] <;>
    rintro (h | ⟨h1, h2⟩ | h | ⟨h1, h2⟩) <;> omega
  · rcases hzx with ⟨hax, hx'⟩ | ⟨hax, hx'⟩ | ⟨hax, hx1, hx2⟩ | ⟨hax, hx1, hx2⟩ <;>
    rcases hzy with ⟨hay, hy'⟩ | ⟨hay, hy'⟩ | ⟨hay, hy1, hy2⟩ | ⟨hay, hy1, hy2⟩ <;>
    rw [hax, hay] <;>
    rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3 | h3 | h3⟩) <;> omega

private lemma walecki_cycle_decomp (m : ℕ) (hm : 2 ≤ m) :
    ∃ τ : Fin m → Equiv.Perm (Fin (2 * m + 1)),
      ∀ u v : Fin (2 * m + 1), u ≠ v →
        ∃! i : Fin m,
          (((τ i).symm u).val + 1) % (2 * m + 1) = ((τ i).symm v).val ∨
          (((τ i).symm v).val + 1) % (2 * m + 1) = ((τ i).symm u).val := by
  let τ : Fin m → Equiv.Perm (Fin (2 * m + 1)) := fun i => (zigzagPerm m).trans (rotPerm m i)
  refine ⟨τ, fun u v huv => ?_⟩
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hiff : ∀ i : Fin m,
      ((((τ i).symm u).val + 1) % (2 * m + 1) = ((τ i).symm v).val ∨
       (((τ i).symm v).val + 1) % (2 * m + 1) = ((τ i).symm u).val) ↔
      ((u.val = 2 * m ∧ (v.val = i.val ∨ v.val = i.val + m)) ∨
       (v.val = 2 * m ∧ (u.val = i.val ∨ u.val = i.val + m)) ∨
       (u.val < 2 * m ∧ v.val < 2 * m ∧
         (u.val + v.val = 2 * i.val ∨ u.val + v.val = 2 * i.val + 1 ∨
          u.val + v.val = 2 * m + 2 * i.val ∨ u.val + v.val = 2 * m + 2 * i.val + 1))) := by
    intro i
    let x := (rotPerm m i).symm u
    let y := (rotPerm m i).symm v
    have hxy : x ≠ y := fun h => huv ((rotPerm m i).symm.injective h)
    have hτu : (τ i).symm u = zigzagInv m x := rfl
    have hτv : (τ i).symm v = zigzagInv m y := rfl
    have hu_lt : u.val < 2 * m + 1 := u.isLt
    have hv_lt : v.val < 2 * m + 1 := v.isLt
    have hi_lt : i.val < m := i.isLt
    rw [cAdj_iff_mod, hτu, hτv, zigzag_adj_iff m hm x y hxy]
    dsimp only [x, y]
    rw [rotPerm_symm_val, rotPerm_symm_val]
    constructor
    · split_ifs <;> rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3 | h3 | h3⟩) <;> omega
    · split_ifs <;> rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3 | h3 | h3 | h3⟩) <;> omega
  by_cases hu : u.val = 2 * m
  · by_cases hv' : v.val < m
    · refine ⟨⟨v.val, hv'⟩, ?_, ?_⟩
      · dsimp only; rw [hiff]; left; exact ⟨hu, Or.inl rfl⟩
      · intro i hi; rw [hiff] at hi; ext; dsimp
        rcases hi with ⟨_, h | h⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · refine ⟨⟨v.val - m, by omega⟩, ?_, ?_⟩
      · dsimp only; rw [hiff]; left; exact ⟨hu, Or.inr (by dsimp; omega)⟩
      · intro i hi; rw [hiff] at hi; ext; dsimp
        rcases hi with ⟨_, h | h⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  · by_cases hv : v.val = 2 * m
    · by_cases hu' : u.val < m
      · refine ⟨⟨u.val, hu'⟩, ?_, ?_⟩
        · dsimp only; rw [hiff]; right; left; exact ⟨hv, Or.inl rfl⟩
        · intro i hi; rw [hiff] at hi; ext; dsimp
          rcases hi with ⟨_, _⟩ | ⟨_, h | h⟩ | ⟨_, _, _⟩ <;> omega
      · refine ⟨⟨u.val - m, by omega⟩, ?_, ?_⟩
        · dsimp only; rw [hiff]; right; left; exact ⟨hv, Or.inr (by dsimp; omega)⟩
        · intro i hi; rw [hiff] at hi; ext; dsimp
          rcases hi with ⟨_, _⟩ | ⟨_, h | h⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases hsum : u.val + v.val < 2 * m
      · refine ⟨⟨(u.val + v.val) / 2, by omega⟩, ?_, ?_⟩
        · dsimp only; rw [hiff]; right; right
          refine ⟨by omega, by omega, ?_⟩
          by_cases hev : (u.val + v.val) % 2 = 0
          · left; dsimp; omega
          · right; left; dsimp; omega
        · intro i hi; rw [hiff] at hi; ext; dsimp
          rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, h | h | h | h⟩ <;> omega
      · refine ⟨⟨(u.val + v.val - 2 * m) / 2, by omega⟩, ?_, ?_⟩
        · dsimp only; rw [hiff]; right; right
          refine ⟨by omega, by omega, ?_⟩
          by_cases hev : (u.val + v.val) % 2 = 0
          · right; right; left; dsimp; omega
          · right; right; right; dsimp; omega
        · intro i hi; rw [hiff] at hi; ext; dsimp
          rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, h | h | h | h⟩ <;> omega

end Walecki

theorem OMA.solution : OMA.R_wp_oberwolfach_problem_R2.H1 := by
  intro n G _ hn hodd hconn hdeg
  rcases hodd with ⟨m, rfl⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨e, he⟩ := connected_two_regular_cycle_perm hn G hconn hdeg
  obtain ⟨τ, hτ⟩ := walecki_cycle_decomp m hm
  refine ⟨m, fun i => e.symm.trans (τ i), fun u v huv => ?_⟩
  have hrewrite : ∀ i : Fin m,
      G.Adj ((e.symm.trans (τ i)).symm u) ((e.symm.trans (τ i)).symm v) ↔
      (((τ i).symm u).val + 1) % (2 * m + 1) = ((τ i).symm v).val ∨
      (((τ i).symm v).val + 1) % (2 * m + 1) = ((τ i).symm u).val := by
    intro i
    change G.Adj (e ((τ i).symm u)) (e ((τ i).symm v)) ↔ _
    exact he ((τ i).symm u) ((τ i).symm v)
  simpa only [hrewrite] using hτ u v huv
