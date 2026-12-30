import OMAReductions.R_arxiv_2008_00573_R3_H1_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2008_00573_R3_H1_R1_H2

open Finset OMA.S_arxiv_2008_00573

def wt {m : ℕ} (r : Bool → Fin m) (j : Fin m) : ℕ :=
  (if r false = j then 1 else 0) + (if r true = j then 1 else 0)

def nextFin {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, hk⟩

def prevFin {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  if _ : i.val = 0 then ⟨k - 1, by omega⟩ else ⟨i.val - 1, by omega⟩

def nextEquiv {k : ℕ} (hk : 0 < k) : Fin k ≃ Fin k where
  toFun := nextFin hk
  invFun := prevFin hk
  left_inv i := by
    have hi := i.isLt
    unfold nextFin
    by_cases h : i.val + 1 < k
    · rw [dif_pos h]; apply Fin.ext; dsimp only [prevFin]; rw [dif_neg (by omega)]; dsimp only; omega
    · rw [dif_neg h]; apply Fin.ext; dsimp only [prevFin]; rw [dif_pos rfl]; dsimp only; omega
  right_inv i := by
    have hi := i.isLt
    unfold prevFin
    by_cases h : i.val = 0
    · rw [dif_pos h]; apply Fin.ext; dsimp only [nextFin]; rw [dif_neg (by omega)]; dsimp only; omega
    · rw [dif_neg h]; apply Fin.ext; dsimp only [nextFin]; rw [dif_pos (by omega)]; dsimp only; omega

theorem cycle_realize {m : ℕ} (t : Fin m → ℕ) (S : Finset (Fin m))
    (hS : S = univ.filter (fun j => 0 < t j))
    (hk2 : 2 ≤ S.card) (ht2 : ∀ j ∈ S, t j = 2) :
    ∃ L : List (Bool → Fin m),
      (∀ j, (L.map fun r => wt r j).sum = t j) ∧
      (∀ z : Fin m → Bool, (∀ r ∈ L, z (r false) = z (r true)) →
        ∀ j₁ j₂, 0 < t j₁ → 0 < t j₂ → z j₁ = z j₂) := by
  classical
  let k := S.card
  have hk0 : 0 < k := by dsimp [k]; omega
  let emb : Fin k ↪o Fin m := S.orderEmbOfFin rfl
  let L : List (Bool → Fin m) :=
    List.ofFn (fun i : Fin k => fun b : Bool => if b then emb (nextEquiv hk0 i) else emb i)
  refine ⟨L, ?_, ?_⟩
  · intro j
    rw [List.map_ofFn, List.sum_ofFn]
    dsimp [wt]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib]
    rw [(nextEquiv hk0).sum_comp (fun i => if emb i = j then (1 : ℕ) else 0)]
    by_cases hj : j ∈ S
    · have hmem : j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hj
      obtain ⟨r, rfl⟩ := hmem
      have hsum : (∑ i : Fin k, if emb i = emb r then (1 : ℕ) else 0) = 1 := by
        simp [emb.injective.eq_iff]
      rw [hsum, ht2 (emb r) hj]
    · have hne : ∀ i : Fin k, emb i ≠ j := by
        intro i heq
        apply hj
        rw [← heq]
        exact Finset.orderEmbOfFin_mem S rfl i
      have hsum : (∑ i : Fin k, if emb i = j then (1 : ℕ) else 0) = 0 := by
        simp [hne]
      have hj0 : t j = 0 := by
        by_contra hpos
        apply hj
        rw [hS]
        exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hpos⟩
      rw [hsum, hj0]
  · intro z hz j₁ j₂ h₁ h₂
    have reach : ∀ (n : ℕ) (hn : n < k), z (emb ⟨n, hn⟩) = z (emb ⟨0, hk0⟩) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have hn' : n < k := by omega
        let r : Bool → Fin m := fun b => if b then emb (nextEquiv hk0 ⟨n, hn'⟩) else emb ⟨n, hn'⟩
        have hr : r ∈ L := by
          dsimp [L]
          rw [List.mem_ofFn]
          exact ⟨⟨n, hn'⟩, rfl⟩
        have hstep := hz r hr
        dsimp [r, nextEquiv, nextFin] at hstep
        rw [dif_pos hn] at hstep
        exact hstep.symm.trans (ih hn')
    have mem1 : j₁ ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin, hS]
      exact mem_filter.mpr ⟨mem_univ _, h₁⟩
    have mem2 : j₂ ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin, hS]
      exact mem_filter.mpr ⟨mem_univ _, h₂⟩
    obtain ⟨⟨i₁, hi₁⟩, rfl⟩ := mem1
    obtain ⟨⟨i₂, hi₂⟩, rfl⟩ := mem2
    exact (reach i₁ hi₁).trans (reach i₂ hi₂).symm

theorem multigraph_realize {m : ℕ} :
    ∀ (e : ℕ) (t : Fin m → ℕ),
      (∑ j, t j) = 2 * e →
      (univ.filter fun j => 0 < t j).Nonempty →
      (univ.filter fun j => 0 < t j).card ≤ e + 1 →
      ∃ L : List (Bool → Fin m),
        (∀ j, (L.map fun r => wt r j).sum = t j) ∧
        (∀ z : Fin m → Bool, (∀ r ∈ L, z (r false) = z (r true)) →
          ∀ j₁ j₂, 0 < t j₁ → 0 < t j₂ → z j₁ = z j₂) := by
  classical
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro t hsum hne hcard
    let S := univ.filter (fun j => 0 < t j)
    have hcardS : S.card ≤ e + 1 := hcard
    have hsumS : (∑ j ∈ S, t j) = 2 * e := by
      rw [← hsum]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp only [S, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hj
      exact hj
    have he0 : 0 < e := by
      obtain ⟨j, hj⟩ := hne
      have hj' := (mem_filter.mp hj).2
      have := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    by_cases hc1 : S.card = 1
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hc1
      have htj₀ : t j₀ = 2 * e := by
        rw [← hsumS, hj₀, Finset.sum_singleton]
      let L : List (Bool → Fin m) := List.replicate e (fun _ => j₀)
      refine ⟨L, ?_, ?_⟩
      · intro j
        simp only [L, List.map_replicate, List.sum_replicate, smul_eq_mul, wt]
        by_cases h : j = j₀
        · subst h; simp [htj₀]; ring
        · have hjnot : j ∉ S := by rw [hj₀]; simp [h]
          have hj0 : t j = 0 := by
            by_contra hpos
            exact hjnot (mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hpos⟩)
          simp [Ne.symm h, hj0]
      · intro z _ j₁ j₂ h₁ h₂
        have m₁ : j₁ ∈ S := mem_filter.mpr ⟨mem_univ _, h₁⟩
        have m₂ : j₂ ∈ S := mem_filter.mpr ⟨mem_univ _, h₂⟩
        rw [hj₀, mem_singleton] at m₁ m₂
        rw [m₁, m₂]
    have hc2 : 2 ≤ S.card := by
      have hposS : 0 < S.card := hne.card_pos
      omega
    by_cases hex1 : ∃ x ∈ S, t x = 1
    · obtain ⟨x, hxS, htx⟩ := hex1
      by_cases he1 : e = 1
      · subst he1
        have hSc2 : S.card = 2 := by omega
        have hrest : (∑ j ∈ S.erase x, t j) = 1 := by
          have := Finset.add_sum_erase S t hxS
          omega
        have hcard_er : (S.erase x).card = 1 := by
          have := Finset.card_erase_add_one hxS
          omega
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard_er
        have hy_er : y ∈ S.erase x := by rw [hy_eq]; simp
        have hyx : y ≠ x := (Finset.mem_erase.mp hy_er).1
        have hty : t y = 1 := by rw [hy_eq, Finset.sum_singleton] at hrest; exact hrest
        have hSxy : S = {x, y} := by
          ext j
          constructor
          · intro hj
            by_cases h : j = x
            · simp [h]
            · have : j ∈ S.erase x := Finset.mem_erase.mpr ⟨h, hj⟩
              rw [hy_eq, Finset.mem_singleton] at this
              simp [this]
          · intro hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact hxS
            · exact (Finset.mem_erase.mp hy_er).2
        let r0 : Bool → Fin m := fun b => if b then y else x
        refine ⟨[r0], ?_, ?_⟩
        · intro j
          simp only [List.map_singleton, List.sum_singleton, wt, r0,
            Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : j = x
          · subst h1; simp [hyx, htx]
          by_cases h2 : j = y
          · subst h2; simp [Ne.symm hyx, hty]
          have hjnot : j ∉ S := by rw [hSxy]; simp [h1, h2]
          have hj0 : t j = 0 := by
            by_contra hpos
            exact hjnot (mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hpos⟩)
          simp [Ne.symm h1, Ne.symm h2, hj0]
        · intro z hz j₁ j₂ h₁ h₂
          have m₁ : j₁ ∈ S := mem_filter.mpr ⟨mem_univ _, h₁⟩
          have m₂ : j₂ ∈ S := mem_filter.mpr ⟨mem_univ _, h₂⟩
          rw [hSxy] at m₁ m₂
          have hxy := hz r0 (by simp)
          dsimp [r0] at hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at m₁ m₂
          rcases m₁ with rfl | rfl <;> rcases m₂ with rfl | rfl <;> first | rfl | exact hxy | exact hxy.symm
      · have hgt : S.card < 2 * e := by omega
        have hex2 : ∃ y ∈ S, 2 ≤ t y := by
          by_contra! hall1
          have hle := Finset.sum_le_card_nsmul S t 1 (fun j hj => by have := hall1 j hj; omega)
          rw [hsumS, smul_eq_mul, mul_one] at hle
          omega
        obtain ⟨y, hyS, hty⟩ := hex2
        have hyx : y ≠ x := by rintro rfl; omega
        let t' : Fin m → ℕ := Function.update (Function.update t x 0) y (t y - 1)
        have ht'_eq : ∀ j, t' j = if j = y then t y - 1 else if j = x then 0 else t j := by
          intro j
          dsimp [t']
          by_cases h1 : j = y
          · subst h1; simp
          · rw [Function.update_of_ne h1]
            by_cases h2 : j = x
            · subst h2; simp [h1]
            · rw [Function.update_of_ne h2]; simp [h1, h2]
        have hS' : univ.filter (fun j => 0 < t' j) = S.erase x := by
          ext j
          simp only [mem_filter, mem_univ, true_and, S, mem_erase, ht'_eq]
          by_cases h1 : j = y
          · subst h1; simp [hyx]; omega
          by_cases h2 : j = x
          · subst h2; simp [h1]
          simp [h1, h2]
        have hsum' : (∑ j, t' j) = 2 * (e - 1) := by
          have h1 := Finset.add_sum_erase univ t' (mem_univ y)
          have h2 := Finset.add_sum_erase (univ.erase y) t' (Finset.mem_erase.mpr ⟨hyx.symm, mem_univ x⟩)
          have h3 := Finset.add_sum_erase univ t (mem_univ y)
          have h4 := Finset.add_sum_erase (univ.erase y) t (Finset.mem_erase.mpr ⟨hyx.symm, mem_univ x⟩)
          have heq_er : ∑ j ∈ (univ.erase y).erase x, t' j = ∑ j ∈ (univ.erase y).erase x, t j := by
            apply Finset.sum_congr rfl
            intro j hj
            have jnx : j ≠ x := (Finset.mem_erase.mp hj).1
            have jny : j ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [ht'_eq, jnx, jny]
          have hty' : t' y = t y - 1 := by simp [ht'_eq]
          have htx' : t' x = 0 := by simp [ht'_eq, hyx.symm]
          omega
        have hcard_er := Finset.card_erase_add_one hxS
        have hne' : (univ.filter fun j => 0 < t' j).Nonempty := by
          rw [hS', ← Finset.card_pos]
          omega
        have hcard' : (univ.filter fun j => 0 < t' j).card ≤ (e - 1) + 1 := by
          rw [hS']
          omega
        obtain ⟨L', hdeg', hconn'⟩ := ih (e - 1) (by omega) t' hsum' hne' hcard'
        let r0 : Bool → Fin m := fun b => if b then y else x
        refine ⟨r0 :: L', ?_, ?_⟩
        · intro j
          rw [List.map_cons, List.sum_cons, hdeg' j, ht'_eq j]
          dsimp only [wt, r0]
          by_cases h1 : j = y
          · subst h1; simp [hyx.symm]; omega
          by_cases h2 : j = x
          · subst h2; simp [h1, hyx, htx]
          simp [Ne.symm h1, Ne.symm h2, h1, h2]
        · intro z hz j₁ j₂ h₁ h₂
          have hxy : z x = z y := hz r0 (List.mem_cons_self ..)
          have hconn_sub := hconn' z (fun r hr => hz r (List.mem_cons_of_mem _ hr))
          have hy_pos : 0 < t' y := by simp [ht'_eq]; omega
          have to_y : ∀ j, 0 < t j → z j = z y := by
            intro j hj
            by_cases hjx : j = x
            · subst hjx; exact hxy
            · apply hconn_sub j y _ hy_pos
              by_cases hjy : j = y
              · subst hjy; exact hy_pos
              · simp [ht'_eq, hjy, hjx, hj]
          exact (to_y j₁ h₁).trans (to_y j₂ h₂).symm
    · push Not at hex1
      have hall2 : ∀ j ∈ S, 2 ≤ t j := by
        intro j hj
        have hpos := (mem_filter.mp hj).2
        have hne1 := hex1 j hj
        omega
      have h2S : 2 * S.card ≤ 2 * e := by
        have := Finset.card_nsmul_le_sum S t 2 hall2
        rw [hsumS, smul_eq_mul] at this
        omega
      by_cases hlt_e : S.card < e
      · have hex3 : ∃ y ∈ S, 3 ≤ t y := by
          by_contra! hall_le2
          have hle := Finset.sum_le_card_nsmul S t 2 (fun j hj => by have := hall_le2 j hj; omega)
          rw [hsumS, smul_eq_mul] at hle
          omega
        obtain ⟨y, hyS, hty⟩ := hex3
        let t' : Fin m → ℕ := Function.update t y (t y - 2)
        have hS' : univ.filter (fun j => 0 < t' j) = S := by
          ext j
          simp only [mem_filter, mem_univ, true_and, S, t']
          by_cases h : j = y
          · subst h; simp; omega
          · rw [Function.update_of_ne h]
        have hsum' : (∑ j, t' j) = 2 * (e - 1) := by
          have h1 := Finset.add_sum_erase univ t' (mem_univ y)
          have h2 := Finset.add_sum_erase univ t (mem_univ y)
          have heq_er : ∑ j ∈ univ.erase y, t' j = ∑ j ∈ univ.erase y, t j := by
            apply Finset.sum_congr rfl
            intro j hj
            exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
          have hty' : t' y = t y - 2 := Function.update_self y (t y - 2) t
          omega
        obtain ⟨L', hdeg', hconn'⟩ := ih (e - 1) (by omega) t' hsum'
          (by rwa [hS']) (by rw [hS']; omega)
        let r0 : Bool → Fin m := fun _ => y
        refine ⟨r0 :: L', ?_, ?_⟩
        · intro j
          rw [List.map_cons, List.sum_cons, hdeg' j]
          dsimp only [wt, r0, t']
          by_cases h : j = y
          · subst h; simp; omega
          · rw [Function.update_of_ne h]; simp [Ne.symm h]
        · intro z hz j₁ j₂ h₁ h₂
          have to_t' : ∀ j, 0 < t j → 0 < t' j := by
            intro j hj
            have : j ∈ univ.filter (fun j => 0 < t' j) := by
              rw [hS']
              exact mem_filter.mpr ⟨mem_univ _, hj⟩
            exact (mem_filter.mp this).2
          exact hconn' z (fun r hr => hz r (List.mem_cons_of_mem _ hr))
            j₁ j₂ (to_t' j₁ h₁) (to_t' j₂ h₂)
      · have heq_e : S.card = e := by omega
        have hall_eq2 : ∀ j ∈ S, t j = 2 := by
          intro j hj
          by_contra hne2
          have h3 : 3 ≤ t j := by have := hall2 j hj; omega
          have hns : (S.erase j).card * 2 ≤ ∑ x ∈ S.erase j, t x := by
            simpa only [smul_eq_mul] using Finset.card_nsmul_le_sum (S.erase j) t 2
              (fun i hi => hall2 i (Finset.mem_of_mem_erase hi))
          have htot : t j + ∑ x ∈ S.erase j, t x = 2 * ((S.erase j).card + 1) := by
            rw [Finset.add_sum_erase S t hj, hsumS, ← heq_e, ← Finset.card_erase_add_one hj]
          omega
        exact cycle_realize t S rfl hc2 hall_eq2

theorem list_tally {X : Type} (L : List X) (h : X → ℕ) :
    (L.map h).sum = ∑ i, h (L.get i) := by
  have h1 := congrArg (fun a : List X => (a.map h).sum) (List.ofFn_get L).symm
  exact h1.trans (by rw [List.map_ofFn, List.sum_ofFn]; rfl)

theorem count_equiv {X Y : Type} [Fintype X] [Fintype Y] (E : X ≃ Y)
    (p : Y → Prop) [DecidablePred p] :
    (univ.filter fun x => p x).card = ∑ a, if p (E a) then 1 else 0 := by
  rw [card_filter]
  exact (E.sum_comp fun a => if p a then (1 : ℕ) else 0).symm

theorem test_of_face {X F : Type} (f : X → F)
    (u : X → Bool) (h : ∀ x y, f x = f y → u x = u y) :
    ∃ z : F → Bool, ∀ x, z (f x) = u x := by
  classical
  refine ⟨fun j => decide (∃ a, f a = j ∧ u a = true), ?_⟩
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨a, h₁, h₂⟩ => (h a x h₁).symm.trans h₂, fun g => ⟨x, rfl, g⟩⟩

theorem solve_one : OMA.R_arxiv_2008_00573_R3_H1_R1.H2 := by
  intro e m hm d t hd ht hds hts hlt _
  have hne : (univ.filter fun j : Fin m => 0 < t j).Nonempty :=
    ⟨⟨0, hm⟩, mem_filter.mpr ⟨mem_univ _, ht ⟨0, hm⟩⟩⟩
  have hcard : (univ.filter fun j : Fin m => 0 < t j).card ≤ e + 1 := by
    have := Finset.card_le_univ (univ.filter fun j : Fin m => 0 < t j)
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨L, hdeg, hconn⟩ := multigraph_realize e t hts hne hcard
  have hlen : L.length = e := by
    have hs : (∑ j, t j) = ∑ _k : Fin L.length, (2 : ℕ) := by
      simp_rw [← hdeg, list_tally]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp [wt, sum_add_distrib]
    simp at hs
    omega
  let X := Fin L.length × Bool × Bool
  let E : X ≃ Flag e := Fintype.equivOfCardEq (by
    simp [OMA.S_arxiv_2008_00573.Flag, X, hlen]; ring)
  let p : Flag e → Flag e := fun a => E ((E.symm a).1, (E.symm a).2.1, !(E.symm a).2.2)
  let q : Flag e → Flag e := fun a => E ((E.symm a).1, !(E.symm a).2.1, (E.symm a).2.2)
  let v : Flag e → Fin 1 := fun _ => 0
  let f : Flag e → Fin m := fun a => L.get (E.symm a).1 (E.symm a).2.2
  refine ⟨p, q, v, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; simp [p]
  · intro a; simp [q]
  · intro a
    refine ⟨?_, ?_, by simp [p, q], ?_⟩
    · intro h; have k := congrArg (fun z => (E.symm z).2.2) h; simp [p] at k
    · intro h; have k := congrArg (fun z => (E.symm z).2.1) h; simp [q] at k
    · intro h; have k := congrArg (fun z => (E.symm z).2.1) h; simp [p, q] at k
  · intro a
    dsimp only [v, f, p, q]
    simp only [Equiv.symm_apply_apply, and_self]
  · intro i
    fin_cases i
    have hd0 : d 0 = 2 * e := by simpa using hds
    simp [v, OMA.S_arxiv_2008_00573.Flag, hd0]
    ring
  · intro j
    rw [count_equiv E (fun a => f a = j), ← hdeg, list_tally, mul_sum, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp only [f, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_bool, wt]
    omega
  · rintro ⟨i, j⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [count_equiv E (fun a => (v a, f a) = (0, j)), Fintype.sum_prod_type]
    refine ⟨∑ a : Fin L.length, ((if L.get a false = j then 1 else 0) +
      (if L.get a true = j then 1 else 0)), ?_⟩
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    simp only [v, f, Equiv.symm_apply_apply, Prod.mk.injEq, true_and, Fintype.sum_bool]
    omega
  · intro u hc
    refine ⟨?_, fun _ x y hfxy => hc x y (Prod.ext (Subsingleton.elim _ _) hfxy)⟩
    intro hup x y _
    have hcf : ∀ a b, f a = f b → u a = u b :=
      fun a b hfab => hc a b (Prod.ext (Subsingleton.elim _ _) hfab)
    obtain ⟨z, hz⟩ := test_of_face f u hcf
    rw [← hz x, ← hz y]
    refine hconn z ?_ (f x) (f y) (ht _) (ht _)
    intro r hr
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    have hh := (hz (p (E (k, false, true)))).trans ((hup _).trans (hz _).symm)
    dsimp only [p, f] at hh
    simp only [Equiv.symm_apply_apply, Bool.not_true] at hh
    exact hh
  · intro u hv _ x y
    exact hv x y (Subsingleton.elim _ _)

end OMA.P_arxiv_2008_00573_R3_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2008_00573_R3_H1_R1.H2 :=
  OMA.P_arxiv_2008_00573_R3_H1_R1_H2.solve_one
