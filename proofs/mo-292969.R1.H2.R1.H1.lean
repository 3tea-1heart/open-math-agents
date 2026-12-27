import OMAReductions.R_mo_292969_R1_H2_R1
import Mathlib

-- Step mo-292969.R1.H2.R1.H1: hypothesis H1 of reduction mo-292969.R1.H2.R1
-- Credit: @chrisneeley

open OMA.S_mo_292969

theorem OMA.solution : OMA.R_mo_292969_R1_H2_R1.H1 := by
  let s : ThreeStrandBraid := generator (⊤ : SimpleGraph (Fin 2)) 0
  let t : ThreeStrandBraid := generator (⊤ : SimpleGraph (Fin 2)) 1
  let L (i : Fin 3) : ThreeStrandBraid := if i = 0 then s * t * s else (s * t) ^ i.val
  let z : ThreeStrandBraid := (s * t) ^ 3
  let R (i j : Fin 3) : Prop := (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0)
  have hbraid : s * t * s = t * s * t := by
    have hrel : (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * FreeGroup.of 0) *
        (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ ∈
        relators (⊤ : SimpleGraph (Fin 2)) :=
      ⟨0, 1, by decide, Or.inl ⟨by decide, rfl⟩⟩
    have hq : PresentedGroup.mk (relators (⊤ : SimpleGraph (Fin 2))) ((FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * FreeGroup.of 0) *
        (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹) = (1 : ThreeStrandBraid) := by
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hrel)
    have hq' : (s * t * s) * (t * s * t)⁻¹ = 1 := by
      simpa [s, t, generator, PresentedGroup.of, map_mul, map_inv] using hq
    exact eq_of_mul_inv_eq_one hq'
  have hz_eq : z = (s * t * s) * (t * s * t) := by
    simp only [z, pow_succ, pow_zero, one_mul, mul_assoc]
  have hL0_sq : L 0 * L 0 = z := by
    simp only [L, ite_true, hz_eq, ← hbraid]
  have hL1_eq : L 1 = s * t := by simp [L]
  have hL2_eq : L 2 = (s * t) ^ 2 := by simp [L]
  have hsz : s * z = z * s := by
    calc
      s * z = s * ((s * t * s) * (t * s * t)) := by rw [hz_eq]
      _ = s * ((t * s * t) * (s * t * s)) := by rw [hbraid]
      _ = (s * t * s) * (t * s * t) * s := by group
      _ = z * s := by rw [← hz_eq]
  have htz : t * z = z * t := by
    calc
      t * z = t * ((s * t * s) * (t * s * t)) := by rw [hz_eq]
      _ = (t * s * t) * (s * t * s) * t := by group
      _ = ((s * t * s) * (t * s * t)) * t := by rw [← hbraid]
      _ = z * t := by rw [← hz_eq]
  have hLz : ∀ i : Fin 3, L i * z = z * L i := by
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · simp only [L, ite_true]
      calc
        s * t * s * z = s * t * (s * z) := by group
        _ = s * t * (z * s) := by rw [hsz]
        _ = s * (t * z) * s := by group
        _ = s * (z * t) * s := by rw [htz]
        _ = (s * z) * t * s := by group
        _ = (z * s) * t * s := by rw [hsz]
        _ = z * (s * t * s) := by group
    · rw [hL1_eq]; simp only [z]; rw [← pow_succ', ← pow_succ]
    · rw [hL2_eq]; simp only [z]; rw [← pow_add, ← pow_add]
  have hLz_list : ∀ l : List (Fin 3), (l.map L).prod * z = z * (l.map L).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, mul_assoc, ih]
      rw [← mul_assoc (L a) z, hLz a, mul_assoc]
  have hLz_inv_list : ∀ l : List (Fin 3), (l.map L).prod * z⁻¹ = z⁻¹ * (l.map L).prod := by
    intro l
    have h := hLz_list l
    calc
      (l.map L).prod * z⁻¹ = z⁻¹ * (z * (l.map L).prod) * z⁻¹ := by group
      _ = z⁻¹ * ((l.map L).prod * z) * z⁻¹ := by rw [h]
      _ = z⁻¹ * (l.map L).prod := by group
  let P (g : ThreeStrandBraid) : Prop :=
    ∃ (l : List (Fin 3)) (m : ℤ), l.IsChain R ∧ g = (l.map L).prod * z ^ m
  have hP1 : P 1 := ⟨[], 0, List.IsChain.nil, by simp⟩
  have hPz : ∀ g, P g → P (z * g) := by
    rintro g ⟨l, m, hl, rfl⟩
    refine ⟨l, m + 1, hl, ?_⟩
    rw [← mul_assoc, ← hLz_list l, mul_assoc, ← zpow_one_add, add_comm]
  have hPz_inv : ∀ g, P g → P (z⁻¹ * g) := by
    rintro g ⟨l, m, hl, rfl⟩
    refine ⟨l, m - 1, hl, ?_⟩
    rw [← mul_assoc, ← hLz_inv_list l, mul_assoc, sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
  have hPL0 : ∀ g, P g → P (L 0 * g) := by
    rintro g ⟨l, m, hl, rfl⟩
    cases l with
    | nil =>
      refine ⟨[0], m, List.isChain_singleton 0, by simp⟩
    | cons a tl =>
      by_cases ha : a = 0
      · subst ha
        have htl : tl.IsChain R := List.IsChain.tail hl
        refine ⟨tl, m + 1, htl, ?_⟩
        simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc, ← mul_assoc, hL0_sq, ← hLz_list tl, mul_assoc, ← zpow_one_add, add_comm]
      · refine ⟨0 :: a :: tl, m, List.IsChain.cons_cons (Or.inl ⟨rfl, ha⟩) hl, ?_⟩
        simp [mul_assoc]
  have hPL1 : ∀ g, P g → P (L 1 * g) := by
    rintro g ⟨l, m, hl, rfl⟩
    cases l with
    | nil =>
      refine ⟨[1], m, List.isChain_singleton 1, by simp⟩
    | cons a tl =>
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> simp) with rfl | rfl | rfl
      · refine ⟨1 :: 0 :: tl, m, List.IsChain.cons_cons (Or.inr ⟨by decide, rfl⟩) hl, ?_⟩
        simp [mul_assoc]
      · have htl : tl.IsChain R := List.IsChain.tail hl
        have h2tl : (2 :: tl).IsChain R := by
          cases tl with
          | nil => exact List.isChain_singleton 2
          | cons b tl' =>
            have hab : R 1 b := List.IsChain.rel hl
            have hb0 : b = 0 := by
              rcases hab with ⟨h10, _⟩ | ⟨_, hb0⟩
              · exact absurd h10 (by decide)
              · exact hb0
            exact List.IsChain.cons_cons (Or.inr ⟨by decide, hb0⟩) htl
        refine ⟨2 :: tl, m, h2tl, ?_⟩
        simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc, ← mul_assoc, show L 1 * L 1 = L 2 by simp [hL1_eq, hL2_eq, pow_two]]
      · have htl : tl.IsChain R := List.IsChain.tail hl
        refine ⟨tl, m + 1, htl, ?_⟩
        simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc, ← mul_assoc,
          show L 1 * L 2 = z by simp [hL1_eq, hL2_eq, z, pow_succ, pow_zero, mul_assoc],
          ← hLz_list tl, mul_assoc, ← zpow_one_add, add_comm]
  have hPL2 : ∀ g, P g → P (L 2 * g) := by
    rintro g ⟨l, m, hl, rfl⟩
    cases l with
    | nil =>
      refine ⟨[2], m, List.isChain_singleton 2, by simp⟩
    | cons a tl =>
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> simp) with rfl | rfl | rfl
      · refine ⟨2 :: 0 :: tl, m, List.IsChain.cons_cons (Or.inr ⟨by decide, rfl⟩) hl, ?_⟩
        simp [mul_assoc]
      · have htl : tl.IsChain R := List.IsChain.tail hl
        refine ⟨tl, m + 1, htl, ?_⟩
        simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc, ← mul_assoc,
          show L 2 * L 1 = z by simp [hL1_eq, hL2_eq, z, pow_succ, pow_zero, mul_assoc],
          ← hLz_list tl, mul_assoc, ← zpow_one_add, add_comm]
      · have htl : tl.IsChain R := List.IsChain.tail hl
        have h1tl : (1 :: tl).IsChain R := by
          cases tl with
          | nil => exact List.isChain_singleton 1
          | cons b tl' =>
            have hab : R 2 b := List.IsChain.rel hl
            have hb0 : b = 0 := by
              rcases hab with ⟨h20, _⟩ | ⟨_, hb0⟩
              · exact absurd h20 (by decide)
              · exact hb0
            exact List.IsChain.cons_cons (Or.inr ⟨by decide, hb0⟩) htl
        refine ⟨1 :: tl, m + 1, h1tl, ?_⟩
        simp only [List.map_cons, List.prod_cons]
        have h22 : L 2 * L 2 = z * L 1 := by
          simp only [hL1_eq, hL2_eq, z, pow_succ, pow_zero, one_mul, mul_assoc]
        calc
          L 2 * (L 2 * (tl.map L).prod * z ^ m)
              = (L 2 * L 2) * (tl.map L).prod * z ^ m := by group
          _ = (z * L 1) * (tl.map L).prod * z ^ m := by rw [h22]
          _ = L 1 * (z * (tl.map L).prod) * z ^ m := by rw [← hLz 1]; group
          _ = L 1 * ((tl.map L).prod * z) * z ^ m := by rw [← hLz_list tl]
          _ = L 1 * (tl.map L).prod * (z * z ^ m) := by group
          _ = L 1 * (tl.map L).prod * z ^ (m + 1) := by rw [← zpow_one_add, add_comm]
  have hs_eq : s = z⁻¹ * (L 2 * L 0) := by
    have h : L 2 * L 0 = z * s := by
      rw [hL2_eq]
      simp only [L, ite_true, z, pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h]; group
  have ht_eq : t = z⁻¹ * (L 0 * L 2) := by
    have h : L 0 * L 2 = z * t := by
      calc
        L 0 * L 2 = (s * t * s) * ((s * t) * (s * t)) := by
          simp only [hL2_eq, L, ite_true, pow_two]
        _ = (t * s * t) * ((s * t) * (s * t)) := by rw [hbraid]
        _ = t * ((s * t) ^ 3) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = t * z := rfl
        _ = z * t := htz
    rw [h]; group
  have hsi_eq : s⁻¹ = z⁻¹ * (L 0 * L 1) := by
    have h : s * (L 0 * L 1) = z := by
      calc
        s * (L 0 * L 1) = s * ((s * t * s) * (s * t)) := by simp only [L, ite_true, hL1_eq]
        _ = s * ((t * s * t) * (s * t)) := by rw [hbraid]
        _ = (s * t * s) * (t * s * t) := by group
        _ = z := hz_eq.symm
    calc
      s⁻¹ = z⁻¹ * (s * (L 0 * L 1)) * s⁻¹ := by rw [h]; group
      _ = z⁻¹ * (L 0 * L 1) := by
        have h' : L 0 * L 1 = s⁻¹ * z := by
          calc
            L 0 * L 1 = s⁻¹ * (s * (L 0 * L 1)) := by group
            _ = s⁻¹ * z := by rw [h]
        rw [h']; calc
          z⁻¹ * (s * (s⁻¹ * z)) * s⁻¹ = s⁻¹ := by group
          _ = z⁻¹ * (z * s⁻¹) := by group
          _ = z⁻¹ * (s⁻¹ * z) := by
            have hsz' : z * s⁻¹ = s⁻¹ * z := by
              calc
                z * s⁻¹ = s⁻¹ * (s * z) * s⁻¹ := by group
                _ = s⁻¹ * (z * s) * s⁻¹ := by rw [hsz]
                _ = s⁻¹ * z := by group
            rw [hsz']
  have hti_eq : t⁻¹ = z⁻¹ * (L 1 * L 0) := by
    have h : (L 1 * L 0) * t = z := by
      rw [hL1_eq]
      simp only [L, ite_true, z, pow_succ, pow_zero, one_mul, mul_assoc]
    have h' : L 1 * L 0 = z * t⁻¹ := by
      calc
        L 1 * L 0 = (L 1 * L 0) * t * t⁻¹ := by group
        _ = z * t⁻¹ := by rw [h]
    rw [h']; group
  have hPs : ∀ g, P g → P (s * g) := fun g hg => by
    rw [hs_eq, mul_assoc, mul_assoc]; exact hPz_inv _ (hPL2 _ (hPL0 _ hg))
  have hPt : ∀ g, P g → P (t * g) := fun g hg => by
    rw [ht_eq, mul_assoc, mul_assoc]; exact hPz_inv _ (hPL0 _ (hPL2 _ hg))
  have hPsi : ∀ g, P g → P (s⁻¹ * g) := fun g hg => by
    rw [hsi_eq, mul_assoc, mul_assoc]; exact hPz_inv _ (hPL0 _ (hPL1 _ hg))
  have hPti : ∀ g, P g → P (t⁻¹ * g) := fun g hg => by
    rw [hti_eq, mul_assoc, mul_assoc]; exact hPz_inv _ (hPL1 _ (hPL0 _ hg))
  let π : FreeGroup (Fin 2) →* ThreeStrandBraid := PresentedGroup.mk (relators (⊤ : SimpleGraph (Fin 2)))
  have hword : ∀ l : List (Fin 2 × Bool), P (π (FreeGroup.mk l)) := by
    intro l
    induction l with
    | nil =>
      have h1 : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := rfl
      rw [h1, map_one]
      exact hP1
    | cons a tl ih =>
      rcases a with ⟨i, b⟩
      have hsplit : FreeGroup.mk ((i, b) :: tl) = FreeGroup.mk [(i, b)] * FreeGroup.mk tl :=
        (@FreeGroup.mul_mk _ [(i, b)] tl).symm
      rw [hsplit, map_mul]
      cases b
      · have hinv : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
          rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
        rw [hinv, map_inv]
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · exact hPsi _ ih
        · exact hPti _ ih
      · have hof : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
        rw [hof]
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · exact hPs _ ih
        · exact hPt _ ih
  intro g
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
  have hw : w = FreeGroup.mk w.toWord := (FreeGroup.mk_toWord (x := w)).symm
  change P (π w)
  rw [hw]
  exact hword w.toWord
