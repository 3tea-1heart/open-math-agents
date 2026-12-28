import OMAStatements.S_mo_209493_c2

namespace OMA.P_mo_209493_c2
open OMA.S_mo_209493_c2

abbrev G := PresentedGroup rels
abbrev s : G := PresentedGroup.of Gen.s
abbrev b : G := PresentedGroup.of Gen.b
abbrev c : G := PresentedGroup.of Gen.c

lemma hs : s * s = c := by
  have h : PresentedGroup.mk rels (FreeGroup.of Gen.s ^ 2 * (FreeGroup.of Gen.c)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [rels])
  rw [map_mul, map_pow, map_inv, mul_inv_eq_one, pow_two] at h
  exact h

lemma hc : c * c = 1 := by
  have h : PresentedGroup.mk rels (FreeGroup.of Gen.c ^ 2) = 1 :=
    PresentedGroup.one_of_mem (by simp [rels])
  rw [map_pow, pow_two] at h
  exact h

lemma hbc : b * c = c * b := by
  have h : PresentedGroup.mk rels (FreeGroup.of Gen.b * FreeGroup.of Gen.c *
      (FreeGroup.of Gen.b)⁻¹ * (FreeGroup.of Gen.c)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [rels])
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

lemma csc : Commute c s := by
  unfold Commute SemiconjBy
  rw [← hs, mul_assoc]

lemma cbc : Commute c b := hbc.symm

/-- Reduced words; `true`: begins with `s`, `false`: begins with a nonzero power of `b`. -/
inductive R : Bool → G → Prop
  | sa (e n : ℤ) : R true (s * (c ^ e * b ^ n))
  | sr {h : G} : R false h → R true (s * h)
  | br {h : G} (n : ℤ) : n ≠ 0 → R true h → R false (b ^ n * h)

def P (g : G) : Prop := (∃ e n : ℤ, g = c ^ e * b ^ n) ∨ ∃ t, R t g

lemma R_c {t : Bool} {g : G} (h : R t g) : R t (c * g) := by
  induction h with
  | sa e n =>
    have : c * (s * (c ^ e * b ^ n)) = s * (c ^ (1 + e) * b ^ n) := by
      rw [← mul_assoc, csc.eq, zpow_add, zpow_one]; simp only [mul_assoc]
    rw [this]; exact R.sa _ _
  | sr _ ih =>
    rw [← mul_assoc, csc.eq, mul_assoc]; exact R.sr ih
  | br n hn _ ih =>
    rw [← mul_assoc, (cbc.zpow_right n).eq, mul_assoc]; exact R.br n hn ih

lemma P_c {g : G} (h : P g) : P (c * g) := by
  rcases h with ⟨e, n, rfl⟩ | ⟨t, h⟩
  · exact Or.inl ⟨1 + e, n, by rw [zpow_add, zpow_one, mul_assoc]⟩
  · exact Or.inr ⟨t, R_c h⟩

lemma P_s {g : G} (h : P g) : P (s * g) := by
  rcases h with ⟨e, n, rfl⟩ | ⟨t, h⟩
  · exact Or.inr ⟨_, R.sa e n⟩
  · cases h with
    | sa e n =>
      rw [← mul_assoc, hs]; exact P_c (Or.inl ⟨e, n, rfl⟩)
    | sr h =>
      rw [← mul_assoc, hs]; exact P_c (Or.inr ⟨_, h⟩)
    | br n hn h => exact Or.inr ⟨_, R.sr (R.br n hn h)⟩

lemma P_b (m : ℤ) {g : G} (h : P g) : P (b ^ m * g) := by
  by_cases hm : m = 0
  · subst hm; simpa using h
  rcases h with ⟨e, n, rfl⟩ | ⟨t, h⟩
  · refine Or.inl ⟨e, m + n, ?_⟩
    rw [← mul_assoc, ← ((cbc.zpow_right m).zpow_left e).eq, mul_assoc, zpow_add]
  · cases h with
    | sa e n => exact Or.inr ⟨_, R.br m hm (R.sa e n)⟩
    | sr h => exact Or.inr ⟨_, R.br m hm (R.sr h)⟩
    | br n hn h =>
      rw [← mul_assoc, ← zpow_add]
      by_cases h0 : m + n = 0
      · rw [h0, zpow_zero, one_mul]; exact Or.inr ⟨_, h⟩
      · exact Or.inr ⟨_, R.br _ h0 h⟩

lemma P_mul (w : FreeGroup Gen) : ∀ g : G, P g → P (PresentedGroup.mk rels w * g) := by
  induction w using FreeGroup.induction_on with
  | C1 => intro g h; simpa using h
  | of x =>
    intro g h
    cases x
    · exact P_s h
    · have := P_b 1 h
      rwa [zpow_one] at this
    · exact P_c h
  | inv_of x _ =>
    intro g h
    rw [map_inv]
    cases x
    · have e : (PresentedGroup.mk rels (FreeGroup.of Gen.s))⁻¹ = c * s := by
        rw [inv_eq_iff_mul_eq_one]
        change s * (c * s) = 1
        rw [csc.eq, ← mul_assoc, hs, hc]
      rw [e, mul_assoc]; exact P_c (P_s h)
    · have := P_b (-1) h
      rwa [zpow_neg_one] at this
    · have e : (PresentedGroup.mk rels (FreeGroup.of Gen.c))⁻¹ = c := by
        rw [inv_eq_iff_mul_eq_one]; exact hc
      rw [e]; exact P_c h
  | mul x y hx hy =>
    intro g h
    rw [map_mul, mul_assoc]; exact hx _ (hy _ h)

lemma P_all (g : G) : P g := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels g
  simpa using P_mul w 1 (Or.inl ⟨0, 0, by simp⟩)

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

def img : Gen → SL
  | Gen.s => S
  | Gen.b => T ^ 2
  | Gen.c => S ^ 2

lemma img_rels : ∀ r ∈ rels, FreeGroup.lift img r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · simp [img]
  · simp only [map_pow, FreeGroup.lift_apply_of, img]; decide +kernel
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, img]; decide +kernel

def f : G →* SL := PresentedGroup.toGroup img_rels

lemma f_s : f s = S := PresentedGroup.toGroup.of img_rels
lemma f_b : f b = T ^ 2 := PresentedGroup.toGroup.of img_rels
lemma f_c : f c = S ^ 2 := PresentedGroup.toGroup.of img_rels

lemma T2z (n : ℤ) : (((T ^ 2) ^ n : SL) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2 * n; 0, 1] := by
  have hT : T = ModularGroup.T := by decide +kernel
  rw [hT, ← zpow_natCast, ← zpow_mul, ModularGroup.coe_T_zpow]
  simp

lemma s0 (M : SL) : (S * M) 0 0 = M 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [S, Matrix.mul_apply, Fin.sum_univ_two]
lemma s1 (M : SL) : (S * M) 1 0 = - M 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [S, Matrix.mul_apply, Fin.sum_univ_two]
lemma b0 (n : ℤ) (M : SL) : ((T ^ 2) ^ n * M) 0 0 = M 0 0 + 2 * n * M 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, T2z]; simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma b1 (n : ℤ) (M : SL) : ((T ^ 2) ^ n * M) 1 0 = M 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, T2z]; simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma S2z (e : ℤ) : (S ^ 2) ^ e = 1 ∨ (S ^ 2) ^ e = -1 := by
  have h : S ^ 2 = -1 := by decide +kernel
  rw [h]
  rcases Int.even_or_odd e with he | he
  · left; exact he.neg_one_zpow
  · right; exact he.neg_one_zpow

lemma f_a (e n : ℤ) : f (c ^ e * b ^ n) = (S ^ 2) ^ e * (T ^ 2) ^ n := by
  rw [map_mul, map_zpow, map_zpow, f_c, f_b]

lemma a_col (e n : ℤ) : (f (c ^ e * b ^ n)) 1 0 = 0 ∧ (f (c ^ e * b ^ n)) 0 0 ≠ 0 := by
  rw [f_a]
  rcases S2z e with h | h <;> rw [h] <;> simp [T2z]

lemma R_col {t : Bool} {g : G} (h : R t g) :
    (t = true → |f g 0 0| < |f g 1 0|) ∧ (t = false → |f g 1 0| < |f g 0 0| ∧ f g 1 0 ≠ 0) := by
  induction h with
  | sa e n =>
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    obtain ⟨h1, h2⟩ := a_col e n
    rw [map_mul, f_s, s0, s1, h1]
    simpa using h2
  | sr _ ih =>
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    rw [map_mul, f_s, s0, s1, abs_neg]
    exact (ih.2 rfl).1
  | @br h n hn _ ih =>
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    have ih := ih.1 rfl
    rw [map_mul, map_zpow, f_b, b0, b1]
    generalize f h 0 0 = p at *
    generalize f h 1 0 = q at *
    have hq : q ≠ 0 := by
      rintro rfl
      simp at ih
      exact absurd ih (not_lt.mpr (abs_nonneg p))
    refine ⟨?_, hq⟩
    have h1 : 1 ≤ |n| := Int.one_le_abs hn
    have h2 : |2 * n * q| = 2 * |n| * |q| := by rw [abs_mul, abs_mul]; norm_num
    have h3 : |2 * n * q| ≤ |p + 2 * n * q| + |p| := by
      have := abs_sub (p + 2 * n * q) p
      simpa using this
    nlinarith [abs_nonneg q]

lemma f_inj : Function.Injective f := by
  rw [injective_iff_map_eq_one]
  intro g hg
  rcases P_all g with ⟨e, n, rfl⟩ | ⟨t, h⟩
  · have hg' := hg
    rw [f_a] at hg'
    have hn : n = 0 := by
      have h01 := congrArg (fun M : SL => M 0 1) hg'
      rcases S2z e with h | h <;> rw [h] at h01 <;> simpa [T2z] using h01
    subst hn
    rw [zpow_zero, mul_one] at hg' ⊢
    rcases Int.even_or_odd' e with ⟨k, rfl | rfl⟩
    · rw [zpow_mul, zpow_ofNat, pow_two, hc, one_zpow]
    · exfalso
      have h2 : (S ^ 2) ^ (2 : ℤ) = 1 := by decide +kernel
      rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hg'
      revert hg'; decide +kernel
  · exfalso
    have := R_col h
    rw [hg] at this
    cases t <;> simp at this

lemma f_range : f.range = Λ := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels g
    have hS : S ∈ Λ := Subgroup.subset_closure (by simp)
    have hT : T ^ 2 ∈ Λ := Subgroup.subset_closure (by simp)
    have : ∀ x, f (PresentedGroup.mk rels (FreeGroup.of x)) ∈ Λ := by
      intro x
      cases x
      · exact f_s ▸ hS
      · exact f_b ▸ hT
      · exact f_c ▸ Λ.pow_mem hS 2
    induction w using FreeGroup.induction_on with
    | C1 => simpa using Λ.one_mem
    | of x => exact this x
    | inv_of x _ => rw [map_inv, map_inv]; exact Λ.inv_mem (this x)
    | mul x y hx hy => rw [map_mul, map_mul]; exact Λ.mul_mem hx hy
  · unfold Λ
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨b, f_b⟩
    · exact ⟨s, f_s⟩

end OMA.P_mo_209493_c2

open OMA.P_mo_209493_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_209493_c2.main := by
  refine ⟨(MonoidHom.ofInjective f_inj).trans (MulEquiv.subgroupCongr f_range), ?_, ?_, ?_⟩
  · exact f_s
  · exact f_b
  · exact f_c
