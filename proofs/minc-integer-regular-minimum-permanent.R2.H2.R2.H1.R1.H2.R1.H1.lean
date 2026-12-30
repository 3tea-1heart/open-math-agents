import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1_H2_R1

open Finset

namespace H1Proof

section Abstract

variable {α : Type*} [Fintype α] [DecidableEq α]

private def Fnat (E : α → α → ℕ) (j k : α) : ℕ :=
  ∑ σ : Equiv.Perm α, if σ k = j then ∏ c ∈ univ.erase k, E (σ c) c else 0

private lemma eq_one_of_dag (E : α → α → ℕ)
    (hdag : ∀ X : Finset α, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0)
    (σ : Equiv.Perm α) (hsupp : ∀ c : α, E (σ c) c ≠ 0) :
    σ = 1 := by
  by_contra hne
  let X : Finset α := univ.filter fun a => σ.symm a ≠ a
  have hX : X.Nonempty := by
    by_contra hemp
    apply hne
    ext c
    have hnot : c ∉ X := fun hc => hemp ⟨c, hc⟩
    simp only [X, mem_filter, mem_univ, true_and, not_not] at hnot
    exact σ.symm_apply_eq.mp hnot |>.symm
  obtain ⟨a, ha, hout⟩ := hdag X hX
  have ha' : σ.symm a ≠ a := (mem_filter.mp ha).2
  have hmem : σ.symm a ∈ X := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro heq
    exact ha' (σ.symm.injective heq)
  have hzero : E a (σ.symm a) = 0 := hout (σ.symm a) hmem ha'
  have hnz : E a (σ.symm a) ≠ 0 := by
    simpa [Equiv.apply_symm_apply] using hsupp (σ.symm a)
  exact hnz hzero

private lemma prod_eq_zero_of_ne_one (E : α → α → ℕ)
    (hdag : ∀ X : Finset α, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0)
    (σ : Equiv.Perm α) (hne : σ ≠ 1) :
    (∏ c : α, E (σ c) c) = 0 := by
  by_contra hnz
  have hsupp : ∀ c : α, E (σ c) c ≠ 0 := fun c hc =>
    hnz (prod_eq_zero (mem_univ c) hc)
  exact hne (eq_one_of_dag E hdag σ hsupp)

private lemma fixed_of_dag (E : α → α → ℕ)
    (hdag : ∀ X : Finset α, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0)
    (j k t : α) (htj : t ≠ j) (τ : Equiv.Perm α) (hτk : τ k = t)
    (htj_nz : E t j ≠ 0) (hsupp : ∀ c : α, c ≠ k → E (τ c) c ≠ 0) :
    τ j = j := by
  let g : α → α := fun a => if a = t then j else τ.symm a
  have hg_nz : ∀ a : α, E a (g a) ≠ 0 := by
    intro a
    by_cases hat : a = t
    · subst a; simpa [g] using htj_nz
    · have hne_k : τ.symm a ≠ k := by
        intro hk
        apply hat
        calc a = τ (τ.symm a) := (τ.apply_symm_apply a).symm
          _ = τ k := by rw [hk]
          _ = t := hτk
      simpa [g, hat, Equiv.apply_symm_apply] using hsupp (τ.symm a) hne_k
  classical
  let X : Finset α := univ.filter fun a => ∃ m : ℕ, g^[m] j = a
  have hX : X.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, 0, rfl⟩⟩
  obtain ⟨a, ha, hout⟩ := hdag X hX
  obtain ⟨m0, hm0⟩ := (mem_filter.mp ha).2
  have hga_mem : g a ∈ X :=
    mem_filter.mpr ⟨mem_univ _, m0 + 1, by rw [Function.iterate_succ_apply', hm0]⟩
  have hga_eq : g a = a := by
    by_contra hne
    exact hg_nz a (hout (g a) hga_mem hne)
  have hat : a ≠ t := by
    intro h
    rw [h] at hga_eq
    simp [g] at hga_eq
    exact htj hga_eq.symm
  have hτa : τ a = a := by
    have hsym : τ.symm a = a := by simpa [g, hat] using hga_eq
    exact (τ.symm_apply_eq.mp hsym).symm
  classical
  have hEx : ∃ m : ℕ, τ (g^[m] j) = g^[m] j ∧ g^[m] j ≠ t :=
    ⟨m0, by rw [hm0, hτa], by rw [hm0]; exact hat⟩
  let m := Nat.find hEx
  have hm : τ (g^[m] j) = g^[m] j ∧ g^[m] j ≠ t := Nat.find_spec hEx
  cases hmeq : m with
  | zero =>
    rw [hmeq] at hm
    simpa using hm.1
  | succ m' =>
    have hstep : g^[m] j = g (g^[m'] j) := by
      rw [hmeq, Function.iterate_succ_apply']
    by_cases hbt : g^[m'] j = t
    · have hj_eq : g^[m] j = j := by rw [hstep, hbt]; simp [g]
      rw [hj_eq] at hm
      exact hm.1
    · have hsym : g^[m] j = τ.symm (g^[m'] j) := by
        rw [hstep]; simp [g, hbt]
      have hb_eq : g^[m'] j = g^[m] j := by
        calc g^[m'] j = τ (τ.symm (g^[m'] j)) := (τ.apply_symm_apply _).symm
          _ = τ (g^[m] j) := by rw [← hsym]
          _ = g^[m] j := hm.1
      have hbad : τ (g^[m'] j) = g^[m'] j ∧ g^[m'] j ≠ t :=
        ⟨by rw [hb_eq]; exact hm.1, hbt⟩
      exact absurd hbad (Nat.find_min hEx (by omega : m' < m))

private lemma diag_mul_Fnat (E : α → α → ℕ)
    (hdag : ∀ X : Finset α, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0)
    (j : α) :
    E j j * Fnat E j j = ∏ c : α, E c c := by
  unfold Fnat
  rw [mul_sum]
  rw [sum_eq_single 1]
  · simp [mul_prod_erase univ (fun c => E c c) (mem_univ j)]
  · intro σ _ hne
    split_ifs with hσ
    · have : E j j * ∏ c ∈ univ.erase j, E (σ c) c = ∏ c : α, E (σ c) c := by
        have := mul_prod_erase univ (fun c => E (σ c) c) (mem_univ j)
        rwa [hσ] at this
      rw [this]
      exact prod_eq_zero_of_ne_one E hdag σ hne
    · simp
  · simp

private lemma off_diag_mul_Fnat (E : α → α → ℕ)
    (hdag : ∀ X : Finset α, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0)
    (j t : α) (htj : t ≠ j) :
    E t j * Fnat E t j = 0 := by
  unfold Fnat
  rw [mul_sum]
  apply sum_eq_zero
  intro σ _
  split_ifs with hσ
  · have hne : σ ≠ 1 := by
      intro h1; subst h1; exact htj hσ.symm
    have : E t j * ∏ c ∈ univ.erase j, E (σ c) c = ∏ c : α, E (σ c) c := by
      have := mul_prod_erase univ (fun c => E (σ c) c) (mem_univ j)
      rwa [hσ] at this
    rw [this]
    exact prod_eq_zero_of_ne_one E hdag σ hne
  · simp

private lemma sum_row_diag (E : α → α → ℕ)
    (hdag : ∀ X : Finset α, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0)
    (j : α) :
    (∑ t : α, E t j * Fnat E t j) = ∏ c : α, E c c := by
  rw [sum_eq_single j]
  · exact diag_mul_Fnat E hdag j
  · intro t _ hne
    exact off_diag_mul_Fnat E hdag j t hne
  · simp

private lemma sum_row_off_diag (E : α → α → ℕ)
    (hdag : ∀ X : Finset α, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0)
    (j k : α) (hjk : j ≠ k) :
    (∑ t ∈ univ.erase j, E t j * Fnat E t k) = E j j * Fnat E j k := by
  unfold Fnat
  simp_rw [mul_sum]
  rw [sum_comm]
  have hstep1 :
      (∑ τ : Equiv.Perm α, ∑ t ∈ univ.erase j,
        E t j * if τ k = t then ∏ c ∈ univ.erase k, E (τ c) c else 0) =
      ∑ τ : Equiv.Perm α,
        if τ j = j then E (τ k) j * ∏ c ∈ univ.erase k, E (τ c) c else 0 := by
    refine sum_congr rfl fun τ _ => ?_
    by_cases hτj : τ j = j
    · have hne : τ k ≠ j := fun hk => hjk (τ.injective (hτj.trans hk.symm))
      rw [if_pos hτj, sum_eq_single (τ k)]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro hnot; exact absurd (mem_erase.mpr ⟨hne, mem_univ _⟩) hnot
    · rw [if_neg hτj]
      refine sum_eq_zero fun t ht => ?_
      have htj : t ≠ j := (mem_erase.mp ht).1
      split_ifs with hτk
      · by_contra hnz
        have h1 : E t j ≠ 0 := left_ne_zero_of_mul hnz
        have h2 : (∏ c ∈ univ.erase k, E (τ c) c) ≠ 0 := right_ne_zero_of_mul hnz
        have hsupp : ∀ c : α, c ≠ k → E (τ c) c ≠ 0 := fun c hc h0 =>
          h2 (prod_eq_zero (mem_erase.mpr ⟨hc, mem_univ c⟩) h0)
        exact hτj (fixed_of_dag E hdag j k t htj τ hτk h1 hsupp)
      · simp
  rw [hstep1]
  let e : Equiv.Perm α ≃ Equiv.Perm α := Equiv.mulRight (Equiv.swap j k)
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun σ _ => ?_
  have he_app (c : α) : e σ c = σ (Equiv.swap j k c) := rfl
  have he_j : e σ j = σ k := by simp [he_app]
  have he_k : e σ k = σ j := by simp [he_app]
  by_cases hσk : σ k = j
  · have h_ej : e σ j = j := by rw [he_j, hσk]
    rw [if_pos h_ej, if_pos hσk]
    have hj_mem : j ∈ univ.erase k := mem_erase.mpr ⟨hjk, mem_univ j⟩
    rw [← mul_prod_erase (univ.erase k) (fun c => E (e σ c) c) hj_mem,
      ← mul_prod_erase (univ.erase k) (fun c => E (σ c) c) hj_mem]
    have hprod_eq :
        (∏ c ∈ (univ.erase k).erase j, E (e σ c) c) =
        ∏ c ∈ (univ.erase k).erase j, E (σ c) c := by
      refine prod_congr rfl fun c hc => ?_
      have hcj : c ≠ j := (mem_erase.mp hc).1
      have hck : c ≠ k := (mem_erase.mp (mem_erase.mp hc).2).1
      rw [he_app, Equiv.swap_apply_of_ne_of_ne hcj hck]
    rw [h_ej, he_k, hprod_eq]
    ring
  · have h_ej : e σ j ≠ j := by rwa [he_j]
    rw [if_neg h_ej, if_neg hσk, mul_zero]

private lemma H1_abstract (E : α → α → ℕ)
    (hdag : ∀ X : Finset α, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0) :
    let P : ℤ := ∏ c : α, (E c c : ℤ)
    (∀ j : α, (E j j : ℤ) * (Fnat E j j : ℤ) = P) ∧
    (∀ j k : α, 2 * (E j j : ℤ) * (Fnat E j k : ℤ) -
      (∑ t : α, (E t j : ℤ) * (Fnat E t k : ℤ)) = if j = k then P else 0) := by
  intro P
  constructor
  · intro j
    have h := diag_mul_Fnat E hdag j
    dsimp [P]
    exact_mod_cast h
  · intro j k
    by_cases hjk : j = k
    · subst k
      rw [if_pos rfl]
      have h1 : (E j j : ℤ) * (Fnat E j j : ℤ) = P := by
        dsimp [P]; exact_mod_cast diag_mul_Fnat E hdag j
      have h2 : (∑ t : α, (E t j : ℤ) * (Fnat E t j : ℤ)) = P := by
        dsimp [P]; exact_mod_cast sum_row_diag E hdag j
      linarith
    · rw [if_neg hjk]
      have hsum : (∑ t : α, E t j * Fnat E t k) =
          E j j * Fnat E j k + ∑ t ∈ univ.erase j, E t j * Fnat E t k :=
        (add_sum_erase univ (fun t => E t j * Fnat E t k) (mem_univ j)).symm
      rw [sum_row_off_diag E hdag j k hjk] at hsum
      have hz : (∑ t : α, (E t j : ℤ) * (Fnat E t k : ℤ)) =
          2 * (E j j : ℤ) * (Fnat E j k : ℤ) := by
        have : (∑ t : α, E t j * Fnat E t k) = 2 * E j j * Fnat E j k := by
          rw [hsum]; ring
        exact_mod_cast this
      linarith

end Abstract

section Transfer

private def extendPerm {n : ℕ} (s : Finset (Fin n)) (σ : Equiv.Perm ↥s) :
    Equiv.Perm (Fin n) where
  toFun c := if hc : c ∈ s then (σ ⟨c, hc⟩).1 else c
  invFun c := if hc : c ∈ s then (σ.symm ⟨c, hc⟩).1 else c
  left_inv c := by
    by_cases hc : c ∈ s
    · simp [hc, (σ ⟨c, hc⟩).2]
    · simp [hc]
  right_inv c := by
    by_cases hc : c ∈ s
    · simp [hc, (σ.symm ⟨c, hc⟩).2]
    · simp [hc]

private lemma extendPerm_apply_mem {n : ℕ} {s : Finset (Fin n)} (σ : Equiv.Perm ↥s)
    {c : Fin n} (hc : c ∈ s) : extendPerm s σ c = (σ ⟨c, hc⟩).1 := by
  simp [extendPerm, hc]

private lemma extendPerm_apply_not_mem {n : ℕ} {s : Finset (Fin n)} (σ : Equiv.Perm ↥s)
    {c : Fin n} (hc : c ∉ s) : extendPerm s σ c = c := by
  simp [extendPerm, hc]

private lemma extendPerm_injective {n : ℕ} (s : Finset (Fin n)) :
    Function.Injective (extendPerm s) := by
  intro σ τ h
  apply Equiv.ext
  rintro ⟨c, hc⟩
  apply Subtype.ext
  have := congrArg (fun q : Equiv.Perm (Fin n) => q c) h
  simpa [extendPerm, hc] using this

private lemma exists_extendPerm {n : ℕ} {s : Finset (Fin n)} (q : Equiv.Perm (Fin n))
    (hfix : ∀ c : Fin n, c ∉ s → q c = c) :
    ∃ σ : Equiv.Perm ↥s, extendPerm s σ = q := by
  have hmem : ∀ c : Fin n, c ∈ s → q c ∈ s := by
    intro c hc
    by_contra hnot
    have hq : q (q c) = q c := hfix (q c) hnot
    have heq : q c = c := q.injective hq
    rw [heq] at hnot
    exact hnot hc
  have hmem_inv : ∀ c : Fin n, c ∈ s → q.symm c ∈ s := by
    intro c hc
    by_contra hnot
    have hq : q (q.symm c) = q.symm c := hfix (q.symm c) hnot
    rw [Equiv.apply_symm_apply] at hq
    exact hnot (hq ▸ hc)
  let σ : Equiv.Perm ↥s := {
    toFun := fun c => ⟨q c.1, hmem c.1 c.2⟩
    invFun := fun c => ⟨q.symm c.1, hmem_inv c.1 c.2⟩
    left_inv := fun c => Subtype.ext (q.symm_apply_apply c.1)
    right_inv := fun c => Subtype.ext (q.apply_symm_apply c.1)
  }
  refine ⟨σ, ?_⟩
  ext c
  by_cases hc : c ∈ s
  · simp [extendPerm, σ, hc]
  · simp [extendPerm, hc, hfix c hc]

private lemma F_eq_Fnat {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ)
    (x v h i : Fin n) (p : Equiv.Perm (Fin n)) (px : p h = x) (pv : p i = v)
    (j k : Fin n) (hj : j ∈ (univ.erase h).erase i) (hk : k ∈ (univ.erase h).erase i) :
    let s := (univ.erase h).erase i
    let E : ↥s → ↥s → ℕ := fun a b => D a.1 (p b.1)
    (∑ q : Equiv.Perm (Fin n),
      if q x = h ∧ q (p k) = j ∧ q v = i then
        ∏ b ∈ ((univ.erase x).erase (p k)).erase v, D (q b) b else 0) =
    Fnat E ⟨j, hj⟩ ⟨k, hk⟩ := by
  intro s E
  have h_not_s : ∀ c : Fin n, c ∉ s ↔ c = h ∨ c = i := by
    intro c
    simp only [s, mem_erase, mem_univ, and_true, not_and_or, not_not, or_comm]
  have hprod_reindex (q : Equiv.Perm (Fin n)) :
      (∏ b ∈ ((univ.erase x).erase (p k)).erase v, D (q b) b) =
      ∏ c ∈ s.erase k, D (q (p c)) (p c) := by
    refine (prod_bij (fun c _ => p c) ?_ ?_ ?_ ?_).symm
    · intro c hc
      simp only [s, mem_erase, mem_univ, and_true] at hc ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro h1; exact hc.2.1 (p.injective (h1.trans pv.symm))
      · intro h1; exact hc.1 (p.injective h1)
      · intro h1; exact hc.2.2 (p.injective (h1.trans px.symm))
    · intro c₁ _ c₂ _ heq; exact p.injective heq
    · intro b hb
      refine ⟨p.symm b, ?_, p.apply_symm_apply b⟩
      simp only [s, mem_erase, mem_univ, and_true] at hb ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro h1; exact hb.2.1 (by rw [← h1, p.apply_symm_apply])
      · intro h1; exact hb.1 (by rw [← pv, ← h1, p.apply_symm_apply])
      · intro h1; exact hb.2.2 (by rw [← px, ← h1, p.apply_symm_apply])
    · intro c _; rfl
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight p.symm
  rw [← Equiv.sum_comp e]
  have he_app (q : Equiv.Perm (Fin n)) (c : Fin n) : e q (p c) = q c := by
    change q (p.symm (p c)) = q c
    simp
  have hrew :
      (∑ q : Equiv.Perm (Fin n),
        if e q x = h ∧ e q (p k) = j ∧ e q v = i then
          ∏ b ∈ ((univ.erase x).erase (p k)).erase v, D (e q b) b else 0) =
      ∑ q : Equiv.Perm (Fin n),
        if q h = h ∧ q i = i ∧ q k = j then
          ∏ c ∈ s.erase k, D (q c) (p c) else 0 := by
    refine sum_congr rfl fun q _ => ?_
    have hx' : e q x = q h := by rw [← px, he_app]
    have hv' : e q v = q i := by rw [← pv, he_app]
    have hk' : e q (p k) = q k := he_app q k
    rw [hx', hv', hk', hprod_reindex (e q)]
    have hpeq : (∏ c ∈ s.erase k, D (e q (p c)) (p c)) = ∏ c ∈ s.erase k, D (q c) (p c) :=
      prod_congr rfl fun c _ => by rw [he_app]
    rw [hpeq]
    have hcond : (q h = h ∧ q k = j ∧ q i = i) ↔ (q h = h ∧ q i = i ∧ q k = j) := by tauto
    rw [if_congr hcond rfl rfl]
  rw [hrew]
  rw [← sum_filter, show Fnat E ⟨j, hj⟩ ⟨k, hk⟩ =
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm ↥s => σ ⟨k, hk⟩ = ⟨j, hj⟩),
        ∏ c ∈ univ.erase ⟨k, hk⟩, E (σ c) c by unfold Fnat; rw [sum_filter]]
  refine (sum_bij (fun σ _ => extendPerm s σ) ?_ ?_ ?_ ?_).symm
  · intro σ hσ
    have hσk : σ ⟨k, hk⟩ = ⟨j, hj⟩ := (mem_filter.mp hσ).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
    · exact extendPerm_apply_not_mem σ (by simp [s])
    · exact extendPerm_apply_not_mem σ (by simp [s])
    · rw [extendPerm_apply_mem σ hk, hσk]
  · intro σ₁ _ σ₂ _ heq
    exact extendPerm_injective s heq
  · intro q hq
    obtain ⟨hqh, hqi, hqk⟩ := (mem_filter.mp hq).2
    have hfix : ∀ c : Fin n, c ∉ s → q c = c := by
      intro c hc
      rcases (h_not_s c).mp hc with rfl | rfl
      · exact hqh
      · exact hqi
    obtain ⟨σ, hσ⟩ := exists_extendPerm q hfix
    refine ⟨σ, ?_, hσ⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply Subtype.ext
    have := congrArg (fun r : Equiv.Perm (Fin n) => r k) hσ
    simpa [extendPerm_apply_mem σ hk, hqk] using this
  · intro σ hσ
    refine (prod_bij (fun c _ => c.1) ?_ ?_ ?_ ?_)
    · intro c hc
      have hck : c ≠ ⟨k, hk⟩ := (mem_erase.mp hc).1
      exact mem_erase.mpr ⟨fun heq => hck (Subtype.ext heq), c.2⟩
    · intro c₁ _ c₂ _ heq; exact Subtype.ext heq
    · intro c hc
      have hck : c ≠ k := (mem_erase.mp hc).1
      have hcs : c ∈ s := (mem_erase.mp hc).2
      exact ⟨⟨c, hcs⟩, mem_erase.mpr ⟨fun heq => hck (congrArg Subtype.val heq), mem_univ _⟩, rfl⟩
    · intro c _
      change D (σ c).1 (p c.1) = D (extendPerm s σ c.1) (p c.1)
      rw [extendPerm_apply_mem σ c.2]

end Transfer

end H1Proof

open H1Proof in
theorem OMA.solution :
    OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro n D x v h i _hxv _hhi p px pv s _hpos hdag P F
  let E : ↥s → ↥s → ℕ := fun a b => D a.1 (p b.1)
  have hdag' : ∀ X : Finset ↥s, X.Nonempty → ∃ a ∈ X, ∀ b ∈ X, b ≠ a → E a b = 0 := by
    intro X hX
    let Y : Finset (Fin n) := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hYs : Y ⊆ s := by
      intro c hc
      obtain ⟨a, _, rfl⟩ := mem_map.mp hc
      exact a.2
    have hYne : Y.Nonempty := hX.map
    obtain ⟨j, hjY, hout⟩ := hdag Y hYs hYne
    obtain ⟨a, haX, rfl⟩ := mem_map.mp hjY
    refine ⟨a, haX, fun b hbX hne => ?_⟩
    exact hout b.1 (mem_map.mpr ⟨b, hbX, rfl⟩) (fun heq => hne (Subtype.ext heq))
  have hP : (∏ c : ↥s, (E c c : ℤ)) = P := by
    change (∏ c : ↥s, (D c.1 (p c.1) : ℤ)) = ∏ c ∈ s, (D c (p c) : ℤ)
    exact prod_coe_sort s (fun c => (D c (p c) : ℤ))
  have hF : ∀ (j : Fin n) (hj : j ∈ s) (k : Fin n) (hk : k ∈ s),
      F j k = (Fnat E ⟨j, hj⟩ ⟨k, hk⟩ : ℤ) := by
    intro j hj k hk
    change ((∑ q : Equiv.Perm (Fin n),
      if q x = h ∧ q (p k) = j ∧ q v = i then
        ∏ b ∈ ((univ.erase x).erase (p k)).erase v, D (q b) b else 0 : ℕ) : ℤ) = _
    exact_mod_cast F_eq_Fnat D x v h i p px pv j k hj hk
  obtain ⟨hdiag, hinv⟩ := H1_abstract E hdag'
  rw [hP] at hdiag hinv
  constructor
  · intro j hj
    rw [hF j hj j hj]
    exact hdiag ⟨j, hj⟩
  · intro j hj k hk
    have hsum : (∑ t ∈ s, (D t (p j) : ℤ) * F t k) =
        ∑ t : ↥s, (E t ⟨j, hj⟩ : ℤ) * (Fnat E t ⟨k, hk⟩ : ℤ) := by
      rw [← sum_coe_sort s (fun t => (D t (p j) : ℤ) * F t k)]
      refine sum_congr rfl fun t _ => ?_
      rw [hF t.1 t.2 k hk]
    rw [hF j hj k hk, hsum]
    have hres := hinv ⟨j, hj⟩ ⟨k, hk⟩
    have hiff : (⟨j, hj⟩ : ↥s) = ⟨k, hk⟩ ↔ j = k := Subtype.ext_iff
    simpa [hiff] using hres

