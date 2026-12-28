import OMAReductions.R_heisenberg_icosahedron_single_metamagnetic_transition_R1
import Mathlib

-- Reduction heisenberg-icosahedron-single-metamagnetic-transition.R1.H2.R2
-- Credit: @TheBeems
-- Use the unrestricted differentiability criterion by @mrjohnson27.
-- The two energy branches need a common orientation only locally at ties.
-- No monotonicity of their difference between ties is assumed.

namespace OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R2
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition IcoGraph
open Set Filter Topology

private theorem noReturn (d : ℝ → ℝ) (hd : Continuous d)
    (a b : ℝ) (hab : a < b) (ha : d a = 0) (hb : d b = 0)
    (orient : ∀ x ∈ Icc a b, d x = 0 → ∃ δ : ℝ, 0 < δ ∧
        (∀ t ∈ Ioo (x - δ) x, d t < 0) ∧
        (∀ t ∈ Ioo x (x + δ), 0 < d t)) : False := by
  obtain ⟨ε, he, _, right⟩ := orient a (left_mem_Icc.mpr hab.le) ha
  obtain ⟨p, hap, hp⟩ := exists_between (lt_min hab (show a < a + ε by linarith))
  have hp' := right p ⟨hap, (lt_min_iff.mp hp).2⟩
  have hpb := (lt_min_iff.mp hp).1
  let Z := Icc p b ∩ {x | d x = 0}
  have hc : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq hd continuous_const)
  have hne : Z.Nonempty := ⟨b, ⟨hpb.le, le_rfl⟩, hb⟩
  obtain ⟨x, hx, least⟩ := hc.exists_isMinOn hne continuousOn_id
  have hx0 : d x = 0 := hx.2
  have hpx : p < x := lt_of_le_of_ne hx.1.1 (by
    intro eq
    rw [eq, hx0] at hp'
    exact lt_irrefl _ hp')
  obtain ⟨δ, hδ, left, _⟩ := orient x ⟨hap.le.trans hpx.le, hx.1.2⟩ hx0
  obtain ⟨t, ht, htx⟩ := exists_between (max_lt hpx (show x - δ < x by linarith))
  obtain ⟨hpt, hdt⟩ := max_lt_iff.mp ht
  have ht' := left t ⟨hdt, htx⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hpt.le hd.continuousOn
    (show (0 : ℝ) ∈ Icc (d t) (d p) from ⟨ht'.le, hp'.le⟩)
  have hux := hu.2.trans_lt htx
  have huZ : u ∈ Z := ⟨⟨hu.1, hux.le.trans hx.1.2⟩, hu0⟩
  exact hux.not_ge (least huZ)

def H1 : Prop :=
  ∀ h : ℝ, 0 < h → h < 5 + Real.sqrt 5 →
    h ∉ Ioo (2.93 : ℝ) 2.95 → DifferentiableAt ℝ groundEnergy h

def H2 : Prop :=
  ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
    ∀ h ∈ Ioo (2.93 : ℝ) 2.95,
      DifferentiableAt ℝ f h ∧ DifferentiableAt ℝ g h ∧
      (∀ᶠ t in 𝓝 h, groundEnergy t = min (f t) (g t)) ∧
      (f h = g h → ∃ δ : ℝ, 0 < δ ∧
        (∀ t ∈ Ioo (h - δ) h, f t < g t) ∧
        (∀ t ∈ Ioo h (h + δ), g t < f t))

theorem main : H1 → H2 →
    OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1.H2 := by
  rintro away ⟨f, g, cf, cg, branches⟩ h k h0 h1 k0 k1 ch ck
  have tie (r : ℝ) (lo : 0 < r) (hi : r < 5 + Real.sqrt 5)
      (bad : ¬DifferentiableAt ℝ groundEnergy r) :
      r ∈ Ioo (2.93 : ℝ) 2.95 ∧ f r = g r := by
    have inside : r ∈ Ioo (2.93 : ℝ) 2.95 := by
      by_contra out
      exact bad (away r lo hi out)
    obtain ⟨df, dg, env, _⟩ := branches r inside
    refine ⟨inside, le_antisymm ?_ ?_⟩
    · by_contra! lt
      have near : ∀ᶠ t in 𝓝 r, g t < f t := (isOpen_lt cg cf).mem_nhds lt
      apply bad
      apply dg.congr_of_eventuallyEq
      filter_upwards [near, env] with t ht he
      exact he.trans (min_eq_right ht.le)
    · by_contra! lt
      have near : ∀ᶠ t in 𝓝 r, f t < g t := (isOpen_lt cf cg).mem_nhds lt
      apply bad
      apply df.congr_of_eventuallyEq
      filter_upwards [near, env] with t ht he
      exact he.trans (min_eq_left ht.le)
  have badh : ¬DifferentiableAt ℝ groundEnergy h := by
    obtain ⟨s, t, hs, ht, st⟩ := ch
    obtain ⟨u, hu, he⟩ := ground_attained h
    refine magnetization_jump_of_distinct_minimizers h s t hs.1 ht.1 ?_ ?_ st
    · exact le_antisymm (ground_le h s hs.1) ((hs.2 u hu).trans_eq he.symm)
    · exact le_antisymm (ground_le h t ht.1) ((ht.2 u hu).trans_eq he.symm)
  obtain ⟨ih, eh⟩ := tie h h0 h1 badh
  have badk : ¬DifferentiableAt ℝ groundEnergy k := by
    obtain ⟨s, t, hs, ht, st⟩ := ck
    obtain ⟨u, hu, he⟩ := ground_attained k
    refine magnetization_jump_of_distinct_minimizers k s t hs.1 ht.1 ?_ ?_ st
    · exact le_antisymm (ground_le k s hs.1) ((hs.2 u hu).trans_eq he.symm)
    · exact le_antisymm (ground_le k t ht.1) ((ht.2 u hu).trans_eq he.symm)
  obtain ⟨ik, ek⟩ := tie k k0 k1 badk
  have exclude (a b : ℝ) (lo : 2.93 < a) (hi : b < 2.95)
      (ea : f a = g a) (eb : f b = g b) (lt : a < b) : False := by
    apply noReturn (fun x => f x - g x) (cf.sub cg) a b lt
      (sub_eq_zero.mpr ea) (sub_eq_zero.mpr eb)
    intro x hx eq
    obtain ⟨δ, pos, l, r⟩ := (branches x
      ⟨lo.trans_le hx.1, hx.2.trans_lt hi⟩).2.2.2 (sub_eq_zero.mp eq)
    exact ⟨δ, pos, fun t ht => sub_neg.mpr (l t ht), fun t ht => sub_pos.mpr (r t ht)⟩
  exact le_antisymm (le_of_not_gt (exclude k h ik.1 ih.2 ek eh))
    (le_of_not_gt (exclude h k ih.1 ik.2 eh ek))

end OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R2
