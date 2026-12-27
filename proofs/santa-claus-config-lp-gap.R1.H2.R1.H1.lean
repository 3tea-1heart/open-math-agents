import OMAReductions.R_santa_claus_config_lp_gap_R1_H2_R1
import Mathlib.Logic.Equiv.Fin.Basic

-- Step santa-claus-config-lp-gap.R1.H2.R1.H1: hypothesis H1 of reduction santa-claus-config-lp-gap.R1.H2.R1
-- Credit: @chrisneeley

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_santa_claus_config_lp_gap_R1_H2_R1.H1 := by
  intro m n d T u C hm hd hT hdeg
  let eP : Fin m × Fin d ≃ Fin (m * d) := finProdFinEquiv
  let eD : Fin m × Fin (d - 1) ≃ Fin (m * (d - 1)) := finProdFinEquiv
  let orig : Fin n ↪ Fin (n + m * (d - 1)) :=
    ⟨Fin.castAdd (m * (d - 1)), Fin.castAdd_injective n (m * (d - 1))⟩
  let dum : Fin m × Fin (d - 1) ↪ Fin (n + m * (d - 1)) :=
    ⟨fun x => Fin.natAdd n (eD x), (Fin.natAdd_injective _ _).comp eD.injective⟩
  have horig_lt : ∀ j : Fin n, (orig j).1 < n := fun j => j.2
  have hdum_ge : ∀ x : Fin m × Fin (d - 1), n ≤ (dum x).1 := fun x => Nat.le_add_right n _
  have horig_ne_dum : ∀ j x, orig j ≠ dum x := by
    intro j x h
    have h1 := horig_lt j
    have h2 := hdum_ge x
    omega
  let v : Fin (n + m * (d - 1)) → ℕ := fun x =>
    if h : x.1 < n then u ⟨x.1, h⟩ else T
  have hv_orig : ∀ j : Fin n, v (orig j) = u j := by
    intro j
    simp [v, orig, j.2]
  have hv_dum : ∀ x : Fin m × Fin (d - 1), v (dum x) = T := by
    intro x
    have hge := hdum_ge x
    have hnot : ¬ (dum x).1 < n := by omega
    simp [v, hnot]
  let B : Fin (m * d) → Fin d → Finset (Fin (n + m * (d - 1))) := fun p b =>
    if hb : b.1 = 0 then
      (C (eP.symm p).1 (eP.symm p).2).map orig
    else
      {dum ((eP.symm p).1, ⟨b.1 - 1, by omega⟩)}
  refine ⟨m * d, n + m * (d - 1), v, B, rfl, rfl, ?_, ?_, ?_⟩
  · intro p b
    by_cases hb : b.1 = 0
    · simp only [B, hb, dite_true, Finset.sum_map, hv_orig]
      exact hT _ _
    · simp only [B, hb, dite_false, Finset.sum_singleton, hv_dum]
      exact le_refl T
  · intro j
    by_cases hj : j.1 < n
    · let j₀ : Fin n := ⟨j.1, hj⟩
      have hj_eq : j = orig j₀ := by ext; rfl
      have hle : ∀ p : Fin (m * d),
          #{b : Fin d | j ∈ B p b} ≤ if j₀ ∈ C (eP.symm p).1 (eP.symm p).2 then 1 else 0 := by
        intro p
        by_cases hmem : j₀ ∈ C (eP.symm p).1 (eP.symm p).2
        · rw [if_pos hmem]
          calc
            #{b : Fin d | j ∈ B p b} ≤ #({⟨0, hd⟩} : Finset (Fin d)) := by
              apply Finset.card_le_card
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
              rw [Finset.mem_singleton]
              by_cases hb0 : b.1 = 0
              · exact Fin.ext hb0
              · exfalso
                simp only [B, hb0, dite_false, Finset.mem_singleton] at hb
                exact horig_ne_dum j₀ _ (hj_eq.symm.trans hb)
            _ = 1 := Finset.card_singleton _
        · rw [if_neg hmem]
          have hemp : (univ.filter fun b : Fin d => j ∈ B p b) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro b _ hjb
            by_cases hb0 : b.1 = 0
            · simp only [B, hb0, dite_true, Finset.mem_map, hj_eq] at hjb
              rcases hjb with ⟨j', hj', heq⟩
              have : j' = j₀ := orig.injective heq
              subst this
              exact hmem hj'
            · simp only [B, hb0, dite_false, Finset.mem_singleton] at hjb
              exact horig_ne_dum j₀ _ (hj_eq.symm.trans hjb)
          simp [hemp]
      calc
        ∑ p : Fin (m * d), #{b : Fin d | j ∈ B p b}
            ≤ ∑ p : Fin (m * d), (if j₀ ∈ C (eP.symm p).1 (eP.symm p).2 then 1 else 0) :=
          Finset.sum_le_sum fun p _ => hle p
        _ = ∑ x : Fin m × Fin d, (if j₀ ∈ C x.1 x.2 then 1 else 0) := by
          refine Fintype.sum_equiv eP.symm _ _ (fun p => rfl)
        _ = ∑ i : Fin m, ∑ k : Fin d, (if j₀ ∈ C i k then 1 else 0) := Fintype.sum_prod_type _
        _ = ∑ i : Fin m, #{k : Fin d | j₀ ∈ C i k} := by
          congr 1; ext i; rw [Finset.card_filter]
        _ ≤ d := hdeg j₀
    · let idx : Fin (m * (d - 1)) := ⟨j.1 - n, by omega⟩
      let x₀ : Fin m × Fin (d - 1) := eD.symm idx
      have hj_eq : j = dum x₀ := by
        ext
        simp only [dum, Function.Embedding.coeFn_mk, Fin.val_natAdd, x₀, Equiv.apply_symm_apply, idx]
        omega
      have hle : ∀ p : Fin (m * d),
          #{b : Fin d | j ∈ B p b} ≤ if (eP.symm p).1 = x₀.1 then 1 else 0 := by
        intro p
        by_cases hi : (eP.symm p).1 = x₀.1
        · rw [if_pos hi]
          calc
            #{b : Fin d | j ∈ B p b} ≤ #({⟨x₀.2.1 + 1, by omega⟩} : Finset (Fin d)) := by
              apply Finset.card_le_card
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
              rw [Finset.mem_singleton]
              by_cases hb0 : b.1 = 0
              · exfalso
                simp only [B, hb0, dite_true, Finset.mem_map] at hb
                rcases hb with ⟨j', _, heq⟩
                exact horig_ne_dum j' x₀ (heq.trans hj_eq)
              · simp only [B, hb0, dite_false, Finset.mem_singleton, hj_eq] at hb
                have hpair := dum.injective hb
                have hr : x₀.2 = ⟨b.1 - 1, by omega⟩ := congrArg Prod.snd hpair
                have hval : x₀.2.1 = b.1 - 1 := congrArg Fin.val hr
                apply Fin.ext
                change b.1 = x₀.2.1 + 1
                omega
            _ = 1 := Finset.card_singleton _
        · rw [if_neg hi]
          have hemp : (univ.filter fun b : Fin d => j ∈ B p b) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro b _ hjb
            by_cases hb0 : b.1 = 0
            · simp only [B, hb0, dite_true, Finset.mem_map] at hjb
              rcases hjb with ⟨j', _, heq⟩
              exact horig_ne_dum j' x₀ (heq.trans hj_eq)
            · simp only [B, hb0, dite_false, Finset.mem_singleton, hj_eq] at hjb
              have hpair := dum.injective hjb
              exact hi (congrArg Prod.fst hpair).symm
          simp [hemp]
      calc
        ∑ p : Fin (m * d), #{b : Fin d | j ∈ B p b}
            ≤ ∑ p : Fin (m * d), (if (eP.symm p).1 = x₀.1 then 1 else 0) :=
          Finset.sum_le_sum fun p _ => hle p
        _ = ∑ x : Fin m × Fin d, (if x.1 = x₀.1 then 1 else 0) := by
          refine Fintype.sum_equiv eP.symm _ _ (fun p => rfl)
        _ = ∑ i : Fin m, ∑ k : Fin d, (if i = x₀.1 then 1 else 0) := Fintype.sum_prod_type _
        _ = d := by simp
        _ ≤ d := le_refl d
  · intro A hAsub hAdisj
    let f : Fin n → Fin m := fun j =>
      if h : ∃ p, orig j ∈ A p then (eP.symm h.choose).1 else ⟨0, hm⟩
    refine ⟨f, fun i => ?_⟩
    have hno_dum : ∃ k : Fin d, ∀ r : Fin (d - 1), dum (i, r) ∉ A (eP (i, k)) := by
      by_contra! hall
      choose g hg using hall
      have hginj : Function.Injective g := by
        intro k₁ k₂ hgk
        by_contra hne
        have hpne : eP (i, k₁) ≠ eP (i, k₂) := fun h => hne (congrArg Prod.snd (eP.injective h))
        have hdis := hAdisj _ _ hpne
        have h1 : dum (i, g k₁) ∈ A (eP (i, k₁)) := hg k₁
        have h2 : dum (i, g k₁) ∈ A (eP (i, k₂)) := hgk ▸ hg k₂
        exact Finset.disjoint_left.mp hdis h1 h2
      have hcard := Fintype.card_le_of_injective g hginj
      simp only [Fintype.card_fin] at hcard
      omega
    obtain ⟨k, hk⟩ := hno_dum
    let p := eP (i, k)
    refine ⟨p, k, ?_⟩
    have hsub : A p ⊆ ((C i k).filter (fun j => f j = i)).map orig := by
      intro x hx
      have hxu := hAsub p hx
      rw [Finset.mem_biUnion] at hxu
      obtain ⟨b', _, hxb'⟩ := hxu
      by_cases hb0 : b'.1 = 0
      · simp only [B, hb0, dite_true, p, Equiv.symm_apply_apply, Finset.mem_map] at hxb'
        obtain ⟨j, hjC, rfl⟩ := hxb'
        rw [Finset.mem_map]
        refine ⟨j, Finset.mem_filter.mpr ⟨hjC, ?_⟩, rfl⟩
        have hex : ∃ q, orig j ∈ A q := ⟨p, hx⟩
        have hchoose : hex.choose = p := by
          by_contra hne
          exact Finset.disjoint_left.mp (hAdisj _ _ hne) hex.choose_spec hx
        simp only [f, hex, dite_true, hchoose, p, Equiv.symm_apply_apply]
      · exfalso
        simp only [B, hb0, dite_false, p, Equiv.symm_apply_apply, Finset.mem_singleton] at hxb'
        rw [hxb'] at hx
        exact hk ⟨b'.1 - 1, by omega⟩ hx
    calc
      ∑ x ∈ A p, v x ≤ ∑ x ∈ ((C i k).filter (fun j => f j = i)).map orig, v x :=
        Finset.sum_le_sum_of_subset hsub
      _ = ∑ j ∈ (C i k).filter (fun j => f j = i), u j := by
        simp [Finset.sum_map, hv_orig]
