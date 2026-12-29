import OMAReductions.R_efx_existence_additive_R2
import Mathlib

-- Step efx-existence-additive.R2.H1: hypothesis H1 of reduction efx-existence-additive.R2
-- Credit: @ordinarybob
-- Licensed under the Apache License, Version 2.0

/-!
# EFX Existence for Identical-Ordering Additive Valuations

We prove Plaut–Roughgarden's EFX existence theorem for agents sharing a common strict ordering over
all goods (`efx-existence-additive.R2.H1`). Goods are sorted in decreasing order of value and
allocated one by one. Before each allocation step, we maximize utilitarian social welfare over all
EFX permutations of the current partial allocation; maximality rules out directed envy cycles, so
an unenvied agent exists. Giving the next (smallest-so-far) good to that unenvied agent preserves
EFX for every agent by the common ordering.
-/

namespace OMA.Proof_efx_existence_additive_R2_H1

open Finset OMA.S_efx_existence_additive

section Cycles

private def IsChain {α : Type} (R : α → α → Prop) (x y : α) : List α → Prop
  | [] => R x y
  | z :: zs => R x z ∧ IsChain R z y zs

private lemma isChain_split {α : Type} {R : α → α → Prop} {x y z : α} {L₁ L₂ : List α}
    (h : IsChain R x y (L₁ ++ z :: L₂)) :
    IsChain R x z L₁ ∧ IsChain R z y L₂ := by
  induction L₁ generalizing x with
  | nil => exact h
  | cons a as ih =>
    rcases h with ⟨hxa, hrest⟩
    rcases ih hrest with ⟨h₁, h₂⟩
    exact ⟨⟨hxa, h₁⟩, h₂⟩

private lemma exists_dup_split {α : Type} {L : List α} (h : ¬ L.Nodup) :
    ∃ (e : α) (L₁ L₂ L₃ : List α), L = L₁ ++ e :: (L₂ ++ e :: L₃) := by
  induction L with
  | nil => exact absurd List.nodup_nil h
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    by_cases hx : x ∈ xs
    · rcases List.append_of_mem hx with ⟨L₂, L₃, rfl⟩
      exact ⟨x, [], L₂, L₃, rfl⟩
    · have hxs : ¬ xs.Nodup := fun hnd => h ⟨hx, hnd⟩
      rcases ih hxs with ⟨e, L₁, L₂, L₃, rfl⟩
      exact ⟨e, x :: L₁, L₂, L₃, rfl⟩

private lemma transGen_to_isChain {α : Type} {R : α → α → Prop} {x y : α}
    (h : Relation.TransGen R x y) : ∃ L : List α, IsChain R x y L := by
  induction h using Relation.TransGen.head_induction_on with
  | single hxy => exact ⟨[], hxy⟩
  | head hxz _ ih =>
    rcases ih with ⟨L, hL⟩
    exact ⟨_ :: L, hxz, hL⟩

private lemma isChain_getElem {α : Type} {R : α → α → Prop} {u y : α} {zs : List α}
    (h : IsChain R u y zs) :
    ∀ k (hk : k < (u :: zs).length),
      R (u :: zs)[k] (if hk' : k + 1 < (u :: zs).length then (u :: zs)[k + 1] else y) := by
  induction zs generalizing u with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simpa [IsChain] using h
  | cons z zs ih =>
    intro k hk
    rcases h with ⟨huz, hrest⟩
    cases k with
    | zero => simpa using huz
    | succ k =>
      have hk1 : k < (z :: zs).length := by simpa using hk
      have hsub := ih hrest k hk1
      by_cases hlt : k + 1 < (z :: zs).length
      · have hlt' : k + 1 + 1 < (u :: z :: zs).length := by simpa using hlt
        simp only [List.getElem_cons_succ, dif_pos hlt', dif_pos hlt] at hsub ⊢
        exact hsub
      · have hlt' : ¬ (k + 1 + 1 < (u :: z :: zs).length) := by simpa using hlt
        simp only [List.getElem_cons_succ, dif_neg hlt', dif_neg hlt] at hsub ⊢
        exact hsub

private lemma exists_simple_cycle_perm {n : ℕ} (R : Fin n → Fin n → Prop)
    (hcyc : ∃ u : Fin n, Relation.TransGen R u u) :
    ∃ (τ : Equiv.Perm (Fin n)) (u : Fin n),
      R u (τ u) ∧ ∀ x : Fin n, τ x = x ∨ R x (τ x) := by
  classical
  have hex : ∃ len : ℕ, ∃ (u : Fin n) (zs : List (Fin n)), zs.length = len ∧ IsChain R u u zs := by
    rcases hcyc with ⟨u, hu⟩
    rcases transGen_to_isChain hu with ⟨zs, hzs⟩
    exact ⟨zs.length, u, zs, rfl, hzs⟩
  let len₀ := Nat.find hex
  have hspec := Nat.find_spec hex
  have hmin : ∀ (u' : Fin n) (zs' : List (Fin n)), IsChain R u' u' zs' → len₀ ≤ zs'.length :=
    fun u' zs' h => Nat.find_min' hex ⟨u', zs', rfl, h⟩
  rcases hspec with ⟨u, zs, hlen, hchain⟩
  have hu_not_mem : u ∉ zs := by
    intro hu
    rcases List.append_of_mem hu with ⟨L₁, L₂, rfl⟩
    have h1 := (isChain_split hchain).1
    have hle := hmin u L₁ h1
    simp only [List.length_append, List.length_cons] at hlen
    omega
  have hzs_nodup : zs.Nodup := by
    by_contra hdup
    rcases exists_dup_split hdup with ⟨e, L₁, L₂, L₃, rfl⟩
    have hsp1 := isChain_split hchain
    have hsp2 := isChain_split hsp1.2
    have hle := hmin e L₂ hsp2.1
    simp only [List.length_append, List.length_cons] at hlen
    omega
  let C : List (Fin n) := u :: zs
  have hC_nodup : C.Nodup := List.nodup_cons.mpr ⟨hu_not_mem, hzs_nodup⟩
  have hC_pos : 0 < C.length := by simp [C]
  let nxt : Fin n → Fin n := fun x =>
    if _ : x ∈ C then C[(C.idxOf x + 1) % C.length]'(Nat.mod_lt _ hC_pos) else x
  let prv : Fin n → Fin n := fun x =>
    if _ : x ∈ C then C[(C.idxOf x + C.length - 1) % C.length]'(Nat.mod_lt _ hC_pos) else x
  have hidx_get : ∀ (k : ℕ) (hk : k < C.length), C.idxOf C[k] = k :=
    fun k hk => List.Nodup.idxOf_getElem hC_nodup k hk
  have hleft : Function.LeftInverse prv nxt := by
    intro x
    by_cases hx : x ∈ C
    · have hk : C.idxOf x < C.length := List.idxOf_lt_length_iff.mpr hx
      have hmem : C[(C.idxOf x + 1) % C.length]'(Nat.mod_lt _ hC_pos) ∈ C := List.getElem_mem _
      simp only [nxt, dif_pos hx, prv, dif_pos hmem, hidx_get]
      have hmod : ((C.idxOf x + 1) % C.length + C.length - 1) % C.length = C.idxOf x := by
        by_cases hlast : C.idxOf x + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlast]
          have hsub : C.idxOf x + 1 + C.length - 1 = C.idxOf x + C.length := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have heq : C.idxOf x + 1 = C.length := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      simp only [hmod, List.getElem_idxOf]
    · simp [nxt, prv, hx]
  have hright : Function.RightInverse prv nxt := by
    intro x
    by_cases hx : x ∈ C
    · have hk : C.idxOf x < C.length := List.idxOf_lt_length_iff.mpr hx
      have hmem : C[(C.idxOf x + C.length - 1) % C.length]'(Nat.mod_lt _ hC_pos) ∈ C :=
        List.getElem_mem _
      simp only [prv, dif_pos hx, nxt, dif_pos hmem, hidx_get]
      have hmod : ((C.idxOf x + C.length - 1) % C.length + 1) % C.length = C.idxOf x := by
        by_cases h0 : C.idxOf x = 0
        · have h1 : (C.idxOf x + C.length - 1) % C.length = C.length - 1 := by
            rw [h0, zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show C.length - 1 + 1 = C.length by omega, Nat.mod_self, h0]
        · have h1 : (C.idxOf x + C.length - 1) % C.length = C.idxOf x - 1 := by
            rw [show C.idxOf x + C.length - 1 = (C.idxOf x - 1) + C.length by omega,
              Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show C.idxOf x - 1 + 1 = C.idxOf x by omega, Nat.mod_eq_of_lt hk]
      simp only [hmod, List.getElem_idxOf]
    · simp [nxt, prv, hx]
  let τ : Equiv.Perm (Fin n) := ⟨nxt, prv, hleft, hright⟩
  have hstep : ∀ x ∈ C, R x (τ x) := by
    intro x hx
    have hk : C.idxOf x < C.length := List.idxOf_lt_length_iff.mpr hx
    have hge := isChain_getElem hchain (C.idxOf x) hk
    have hx_eq : C[C.idxOf x] = x := List.getElem_idxOf hk
    change R x (nxt x)
    simp only [nxt, dif_pos hx]
    by_cases hlt : C.idxOf x + 1 < C.length
    · rw [dif_pos hlt, hx_eq] at hge
      have hmod : (C.idxOf x + 1) % C.length = C.idxOf x + 1 := Nat.mod_eq_of_lt hlt
      simpa only [hmod] using hge
    · rw [dif_neg hlt, hx_eq] at hge
      have heq : C.idxOf x + 1 = C.length := by omega
      have hmod : (C.idxOf x + 1) % C.length = 0 := by rw [heq, Nat.mod_self]
      have h0 : C[0]'hC_pos = u := rfl
      simpa only [hmod, h0] using hge
  refine ⟨τ, u, hstep u List.mem_cons_self, fun x => ?_⟩
  by_cases hx : x ∈ C
  · exact Or.inr (hstep x hx)
  · exact Or.inl (by simp [τ, nxt, hx])

private lemma exists_source_of_acyclic {n : ℕ} (hn : 0 < n) (R : Fin n → Fin n → Prop)
    (hacyc : ∀ u : Fin n, ¬ Relation.TransGen R u u) :
    ∃ j₀ : Fin n, ∀ i : Fin n, ¬ R i j₀ := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let T : Fin n → Fin n → Prop := Relation.TransGen R
  have hirr : ∀ x, ¬ T x x := hacyc
  have htr : ∀ x y z, T x y → T y z → T x z := fun _ _ _ h1 h2 => Relation.TransGen.trans h1 h2
  have hsub : ∀ S : Finset (Fin n), S.Nonempty → ∃ j ∈ S, ∀ i ∈ S, ¬ T i j := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert a s has ih =>
      intro _
      by_cases hs : s.Nonempty
      · rcases ih hs with ⟨j, hj, hmin⟩
        by_cases ha : T a j
        · refine ⟨a, Finset.mem_insert_self a s, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact hirr i
          · intro hia
            exact hmin i his (htr i a j hia ha)
        · refine ⟨j, Finset.mem_insert_of_mem hj, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact ha
          · exact hmin i his
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨a, Finset.mem_singleton_self a, fun i hi => ?_⟩
        have hia : i = a := Finset.mem_singleton.mp hi
        subst hia
        exact hirr i
  rcases hsub Finset.univ hne with ⟨j₀, _, hj₀⟩
  exact ⟨j₀, fun i hi => hj₀ i (Finset.mem_univ i) (Relation.TransGen.single hi)⟩

end Cycles

end OMA.Proof_efx_existence_additive_R2_H1

theorem OMA.solution : OMA.R_efx_existence_additive_R2.H1 := by
  classical
  open Finset OMA.S_efx_existence_additive in
  intro n m w hn hpos hinj hord
  let i₀ : Fin n := ⟨0, hn⟩
  have hval_inj : Function.Injective (fun g : Fin m => -w i₀ g) := by
    intro g k hgk
    have hwk : w i₀ g = w i₀ k := by linarith
    have heq : ({g} : Finset (Fin m)) = {k} := hinj i₀ (by simpa using hwk)
    exact Finset.singleton_injective heq
  let S : Finset ℝ := Finset.univ.image (fun g : Fin m => -w i₀ g)
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ hval_inj, Finset.card_fin]
  let f : Fin m ≃o S := S.orderIsoOfFin hScard
  let ord : Fin m → Fin m := fun a => (Finset.mem_image.mp (f a).2).choose
  have hord_val : ∀ a : Fin m, -w i₀ (ord a) = (f a).1 :=
    fun a => (Finset.mem_image.mp (f a).2).choose_spec.2
  have hord_anti : ∀ (a b : Fin m), a < b → ∀ i : Fin n, w i (ord b) < w i (ord a) := by
    intro a b hab i
    have hflt : (f a).1 < (f b).1 := f.strictMono hab
    have h0 : w i₀ (ord b) < w i₀ (ord a) := by
      have ha := hord_val a
      have hb := hord_val b
      linarith
    exact hord i₀ i (ord b) (ord a) h0
  have hord_inj : Function.Injective ord := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hord_anti a b hlt i₀).ne (congrArg (w i₀) hab.symm)
    · exact (hord_anti b a hgt i₀).ne (congrArg (w i₀) hab)
  have hord_surj : Function.Surjective ord := Finite.injective_iff_surjective.mp hord_inj
  let P : ℕ → Finset (Fin m) := fun t =>
    (Finset.univ.filter fun a : Fin m => a.val < t).image ord
  let Valid : ℕ → (Fin n → Finset (Fin m)) → Prop := fun t B =>
    (∀ i j : Fin n, i ≠ j → Disjoint (B i) (B j)) ∧
    Finset.univ.biUnion B = P t ∧
    (∀ i j : Fin n, i ≠ j → ∀ g ∈ B j, (∑ x ∈ (B j).erase g, w i x) ≤ ∑ x ∈ B i, w i x)
  have hstep_elim : ∀ (t : ℕ) (B : Fin n → Finset (Fin m)), Valid t B →
      ∃ B' : Fin n → Finset (Fin m), Valid t B' ∧
        ∀ i : Fin n, ∃ j₀ : Fin n, True := fun _ B hB => ⟨B, hB, fun _ => ⟨⟨0, hn⟩, trivial⟩⟩
  clear hstep_elim
  have hdecycle : ∀ (t : ℕ) (B : Fin n → Finset (Fin m)), Valid t B →
      ∃ B' : Fin n → Finset (Fin m), Valid t B' ∧
        ∃ j₀ : Fin n, ∀ i : Fin n, (∑ x ∈ B' j₀, w i x) ≤ ∑ x ∈ B' i, w i x := by
    intro t B hB
    let Good : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Valid t (B ∘ σ)
    have h1_mem : (1 : Equiv.Perm (Fin n)) ∈ Good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [Function.comp_def] using hB
    let welfare : Equiv.Perm (Fin n) → ℝ := fun σ => ∑ i : Fin n, ∑ x ∈ B (σ i), w i x
    obtain ⟨σ, hσ_mem, hσ_max⟩ := Finset.exists_max_image Good welfare ⟨1, h1_mem⟩
    have hBσ : Valid t (B ∘ σ) := (Finset.mem_filter.mp hσ_mem).2
    let B' : Fin n → Finset (Fin m) := B ∘ σ
    let envies : Fin n → Fin n → Prop := fun i j => (∑ x ∈ B' i, w i x) < ∑ x ∈ B' j, w i x
    have hacyc : ∀ u : Fin n, ¬ Relation.TransGen envies u u := by
      intro u hu
      obtain ⟨τ, u₀, hu₀, hτ⟩ :=
        OMA.Proof_efx_existence_additive_R2_H1.exists_simple_cycle_perm envies ⟨u, hu⟩
      have hle_self : ∀ i : Fin n, (∑ x ∈ B' i, w i x) ≤ ∑ x ∈ B' (τ i), w i x := by
        intro i
        rcases hτ i with heq | hlt
        · rw [heq]
        · exact hlt.le
      let σ' : Equiv.Perm (Fin n) := σ * τ
      have hvalid_next : Valid t (B ∘ σ') := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij
          change Disjoint (B' (τ i)) (B' (τ j))
          exact hBσ.1 (τ i) (τ j) (fun h => hij (τ.injective h))
        · rw [← hBσ.2.1]
          ext g
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply, σ',
            Equiv.Perm.mul_apply]
          constructor
          · rintro ⟨i, hi⟩
            exact ⟨τ i, hi⟩
          · rintro ⟨i, hi⟩
            exact ⟨τ.symm i, by simpa using hi⟩
        · intro i j hij g hg
          change (∑ x ∈ (B' (τ j)).erase g, w i x) ≤ ∑ x ∈ B' (τ i), w i x
          have hg' : g ∈ B' (τ j) := hg
          by_cases hit : i = τ j
          · rw [← hit] at hg' ⊢
            have hadd := Finset.add_sum_erase (B' i) (w i) hg'
            have hlt : (∑ x ∈ (B' i).erase g, w i x) < ∑ x ∈ B' i, w i x := by
              linarith [hpos i g]
            exact hlt.le.trans (hle_self i)
          · exact (hBσ.2.2 i (τ j) hit g hg').trans (hle_self i)
      have hmem_next : σ' ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid_next⟩
      have hwf_gt : welfare σ < welfare σ' := by
        apply Finset.sum_lt_sum
        · intro i _
          exact hle_self i
        · exact ⟨u₀, Finset.mem_univ u₀, hu₀⟩
      exact (not_lt_of_ge (hσ_max σ' hmem_next)) hwf_gt
    obtain ⟨j₀, hj₀⟩ := OMA.Proof_efx_existence_additive_R2_H1.exists_source_of_acyclic hn envies hacyc
    exact ⟨B', hBσ, j₀, fun i => le_of_not_gt (hj₀ i)⟩
  have hind : ∀ t : ℕ, t ≤ m → ∃ B : Fin n → Finset (Fin m), Valid t B := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
      · intro _ _ _; simp
      · ext g
        simp [P]
      · intro _ _ _ g hg
        simp at hg
    | succ t ih =>
      intro htm
      obtain ⟨B₀, hB₀⟩ := ih (by omega)
      obtain ⟨B, hB, j₀, hj₀⟩ := hdecycle t B₀ hB₀
      have ht_lt : t < m := by omega
      let gₜ : Fin m := ord ⟨t, ht_lt⟩
      have hgₜ_not : gₜ ∉ P t := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨a, ha, haeq⟩
        have ha_lt : a.val < t := (Finset.mem_filter.mp ha).2
        have hfin : a = ⟨t, ht_lt⟩ := hord_inj haeq
        have : a.val = t := congrArg Fin.val hfin
        omega
      have hgₜ_notB : ∀ j : Fin n, gₜ ∉ B j := by
        intro j hj
        apply hgₜ_not
        rw [← hB.2.1]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
      have hP_succ : P (t + 1) = insert gₜ (P t) := by
        ext g
        simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨a, ha, rfl⟩
          by_cases hat : a.val < t
          · exact Or.inr ⟨a, hat, rfl⟩
          · have heq : a = ⟨t, ht_lt⟩ := Fin.ext (by dsimp; omega)
            exact Or.inl (congrArg ord heq)
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact ⟨⟨t, ht_lt⟩, Nat.lt_succ_self t, rfl⟩
          · exact ⟨a, by omega, rfl⟩
      have hgₜ_min : ∀ g ∈ P t, ∀ i : Fin n, w i gₜ ≤ w i g := by
        intro g hg i
        rcases Finset.mem_image.mp hg with ⟨a, ha, rfl⟩
        have ha_lt : a < ⟨t, ht_lt⟩ := (Finset.mem_filter.mp ha).2
        exact (hord_anti a ⟨t, ht_lt⟩ ha_lt i).le
      let B' : Fin n → Finset (Fin m) := fun j => if j = j₀ then insert gₜ (B j₀) else B j
      refine ⟨B', ?_, ?_, ?_⟩
      · intro i j hij
        by_cases hi : i = j₀
        · subst hi
          have hj : j ≠ i := hij.symm
          simp only [B', if_pos rfl, if_neg hj, Finset.disjoint_insert_left]
          exact ⟨hgₜ_notB j, hB.1 i j hij⟩
        · by_cases hj : j = j₀
          · subst hj
            simp only [B', if_neg hi, if_pos rfl, Finset.disjoint_insert_right]
            exact ⟨hgₜ_notB i, hB.1 i j hij⟩
          · simp only [B', if_neg hi, if_neg hj]
            exact hB.1 i j hij
      · rw [hP_succ, ← hB.2.1]
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hjj : j = j₀
          · subst hjj
            simp only [B', if_pos rfl, Finset.mem_insert] at hj
            rcases hj with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr ⟨j, hmem⟩
          · simp only [B', if_neg hjj] at hj
            exact Or.inr ⟨j, hj⟩
        · rintro (rfl | ⟨j, hj⟩)
          · exact ⟨j₀, by simp [B']⟩
          · by_cases hjj : j = j₀
            · subst hjj
              exact ⟨j, by simp [B', hj]⟩
            · exact ⟨j, by simp [B', hjj, hj]⟩
      · intro i j hij g hg
        have hBi_le : (∑ x ∈ B i, w i x) ≤ ∑ x ∈ B' i, w i x := by
          by_cases hi : i = j₀
          · subst hi
            simp only [B', if_pos rfl, Finset.sum_insert (hgₜ_notB i)]
            linarith [hpos i gₜ]
          · simp [B', hi]
        by_cases hj : j = j₀
        · subst hj
          have hi : i ≠ j := hij
          simp only [B', if_pos rfl, if_neg hi] at hg ⊢
          by_cases hgg : g = gₜ
          · subst hgg
            rw [Finset.erase_insert (hgₜ_notB j)]
            exact hj₀ i
          · have hg_in : g ∈ B j := (Finset.mem_insert.mp hg).resolve_left hgg
            have hg_Pt : g ∈ P t := by
              rw [← hB.2.1]
              exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hg_in⟩
            have hle_g : w i gₜ ≤ w i g := hgₜ_min g hg_Pt i
            have herase : (insert gₜ (B j)).erase g = insert gₜ ((B j).erase g) :=
              Finset.erase_insert_of_ne (Ne.symm hgg)
            have hnot_er : gₜ ∉ (B j).erase g := fun h => hgₜ_notB j (Finset.mem_of_mem_erase h)
            rw [herase, Finset.sum_insert hnot_er]
            have hadd := Finset.add_sum_erase (B j) (w i) hg_in
            linarith [hj₀ i]
        · simp only [B', if_neg hj] at hg ⊢
          exact (hB.2.2 i j hij g hg).trans hBi_le
  obtain ⟨B, hdisj, hcov, hefx⟩ := hind m le_rfl
  have hPm : P m = Finset.univ := by
    ext g
    simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hord_surj g with ⟨a, rfl⟩
    exact ⟨a, a.isLt, rfl⟩
  have hcov_all : ∀ g : Fin m, ∃ j : Fin n, g ∈ B j := by
    intro g
    have : g ∈ Finset.univ.biUnion B := by rw [hcov, hPm]; exact Finset.mem_univ g
    rcases Finset.mem_biUnion.mp this with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let a : Fin m → Fin n := fun g => (hcov_all g).choose
  have ha_mem : ∀ g : Fin m, g ∈ B (a g) := fun g => (hcov_all g).choose_spec
  have ha_iff : ∀ (g : Fin m) (j : Fin n), a g = j ↔ g ∈ B j := by
    intro g j
    constructor
    · rintro rfl; exact ha_mem g
    · intro hgj
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (a g) j hne) (ha_mem g) hgj
  refine ⟨a, ?_⟩
  intro i j hij g hgj _
  have hg_Bj : g ∈ B j := (ha_iff g j).mp hgj
  have hfil_j : Finset.univ.filter (fun x : Fin m => a x = j ∧ some x ≠ some g) = (B j).erase g := by
    ext x
    simp [ha_iff, and_comm]
  have hfil_i : Finset.univ.filter (fun x : Fin m => a x = i ∧ some x ≠ none) = B i := by
    ext x
    simp [ha_iff]
  unfold bundleVal
  rw [hfil_j, hfil_i]
  exact hefx i j hij g hg_Bj
