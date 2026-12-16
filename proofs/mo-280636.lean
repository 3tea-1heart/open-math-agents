import OMAStatements.S_mo_280636
import Mathlib.Analysis.SpecialFunctions.Sqrt

-- Problem: Are there Alexander-Whitney maps in geometric homology?
-- Upstream: formal-conjectures statements/mo-280636.lean:0 (declaration OMA.S_mo_280636.main)

open OMA.S_mo_280636
open scoped ENNReal

namespace OMA

noncomputable def bend (x : ℝ) : ℝ := (x + x ^ 2) / 2
noncomputable def unbend (x : ℝ) : ℝ := (Real.sqrt (1 + 8 * x) - 1) / 2
def flipI (x : ℝ) : ℝ := 1 - x

lemma bend_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) bend := by
  unfold bend
  fun_prop

lemma flipI_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) flipI := by
  unfold flipI
  fun_prop

lemma smooth_interval {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) : SmoothOnInterval f := by
  exact ⟨Set.univ, isOpen_univ, Set.subset_univ _, hf.contDiffOn⟩

lemma bend_diffeo : IntervalDiffeomorphism bend unbend := by
  refine ⟨smooth_interval bend_smooth, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Set.Ioi (-(1/8 : ℝ)), isOpen_Ioi, ?_, ?_⟩
    · intro x hx
      change 0 ≤ x ∧ x ≤ 1 at hx
      change -(1/8 : ℝ) < x
      linarith [hx.1]
    · unfold unbend
      have hd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => 1 + 8 * x)
          (Set.Ioi (-(1/8 : ℝ))) := by fun_prop
      have hs := hd.sqrt (by intro x hx; change -(1/8 : ℝ) < x at hx; linarith)
      exact (hs.sub contDiffOn_const).div_const 2
  · intro x hx
    change 0 ≤ x ∧ x ≤ 1 at hx
    change 0 ≤ bend x ∧ bend x ≤ 1
    unfold bend
    constructor
    · have := hx.1
      positivity
    · nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  · intro x hx
    change 0 ≤ x ∧ x ≤ 1 at hx
    change 0 ≤ unbend x ∧ unbend x ≤ 1
    have hpos : 0 ≤ 1 + 8 * x := by linarith [hx.1]
    have hs := Real.sq_sqrt hpos
    have h₁ : 1 ≤ Real.sqrt (1 + 8 * x) := by
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 1 + Real.sqrt (1 + 8 * x) by positivity), hx.1]
    have h₃ : Real.sqrt (1 + 8 * x) ≤ 3 := by nlinarith [hx.2]
    unfold unbend
    constructor <;> linarith
  · intro x hx
    change 0 ≤ x ∧ x ≤ 1 at hx
    unfold unbend bend
    have hh : 1 + 8 * ((x + x ^ 2) / 2) = (1 + 2*x)^2 := by ring
    rw [hh, Real.sqrt_sq (by linarith [hx.1])]
    ring
  · intro x hx
    change 0 ≤ x ∧ x ≤ 1 at hx
    have hpos : 0 ≤ 1 + 8 * x := by linarith [hx.1]
    have hs := Real.sq_sqrt hpos
    unfold bend unbend
    nlinarith

lemma flipI_diffeo : IntervalDiffeomorphism flipI flipI := by
  refine ⟨smooth_interval flipI_smooth, smooth_interval flipI_smooth, ?_, ?_, ?_, ?_⟩
  all_goals
    intro x hx
    change 0 ≤ x ∧ x ≤ 1 at hx
    try change flipI (flipI x) = x
    unfold flipI
    first | constructor <;> linarith [hx.1, hx.2] | ring

-- Every point of a finite set covered by its image under bend is a fixed point.
lemma bend_fixed (s : Finset ℝ) (hs : ∀ x ∈ s, ∃ y ∈ s, bend y = x) {x : ℝ} (hx : x ∈ s) :
    x = 0 ∨ x = 1 := by
  classical
  have hbound : ∀ u ∈ s, -(1/8 : ℝ) ≤ u := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := hs u hu
    unfold bend
    nlinarith [sq_nonneg (v + 1/2)]
  have hm : ∀ u ∈ s, ∀ v ∈ s, u ≤ v → bend u ≤ bend v := by
    intro u hu v hv h
    have hpos : 0 ≤ 1 + v + u := by linarith [hbound u hu, hbound v hv]
    unfold bend
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hpos]
  have hfix : bend x = x := by
    rcases lt_trichotomy x (bend x) with hu | he | hd
    · let t := s.filter (fun y => y < bend y)
      have ht : t.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hu⟩⟩
      have hz := Finset.mem_filter.mp (Finset.min'_mem t ht)
      obtain ⟨y, hy, he⟩ := hs (t.min' ht) hz.1
      have hylt : y < t.min' ht := by
        by_contra! hle
        have := hm _ hz.1 y hy hle
        linarith [hz.2]
      exact False.elim ((not_lt_of_ge (Finset.min'_le t y (Finset.mem_filter.mpr ⟨hy, he ▸ hylt⟩))) hylt)
    · exact he.symm
    · let t := s.filter (fun y => bend y < y)
      have ht : t.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hd⟩⟩
      have hz := Finset.mem_filter.mp (Finset.max'_mem t ht)
      obtain ⟨y, hy, he⟩ := hs (t.max' ht) hz.1
      have hylt : t.max' ht < y := by
        by_contra! hle
        have := hm y hy _ hz.1 hle
        linarith [hz.2]
      exact False.elim ((not_lt_of_ge (Finset.le_max' t y (Finset.mem_filter.mpr ⟨hy, he ▸ hylt⟩))) hylt)
  have hp : x * (x - 1) = 0 := by
    unfold bend at hfix
    nlinarith
  rcases mul_eq_zero.mp hp with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

lemma coord_fixed (c : Coefficients) (hc : Finsupp.mapDomain (pairMap bend) c = c)
    (π : ℝ × ℝ → ℝ) (hπ : ∀ p, π (pairMap bend p) = bend (π p))
    {p : ℝ × ℝ} (hp : p ∈ c.support) : π p = 0 ∨ π p = 1 := by
  classical
  apply bend_fixed (c.support.image π) _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  rw [← hc] at hz
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
  exact ⟨π y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, (hπ y).symm.trans (congrArg π he)⟩

lemma four (c : Coefficients) (hc : Finsupp.mapDomain (pairMap bend) c = c) :
    c = Finsupp.single (0,0) (c (0,0)) + Finsupp.single (0,1) (c (0,1)) +
        Finsupp.single (1,0) (c (1,0)) + Finsupp.single (1,1) (c (1,1)) := by
  classical
  ext p
  rcases p with ⟨x, y⟩
  have hn : (0 : ℝ) ≠ 1 := zero_ne_one
  by_cases hx : x = 0 ∨ x = 1 <;> by_cases hy : y = 0 ∨ y = 1
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hn, Ne.symm hn]
  all_goals
    have hz : c (x,y) = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hp
      first
      | exact hx (coord_fixed c hc Prod.fst (fun _ => rfl) hp)
      | exact hy (coord_fixed c hc Prod.snd (fun _ => rfl) hp)
    simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, hz]
    first
    | have hy₀ : (0 : ℝ) ≠ y := Ne.symm (fun h => hy (Or.inl h))
      have hy₁ : (1 : ℝ) ≠ y := Ne.symm (fun h => hy (Or.inr h))
      simp [hy₀, hy₁]
    | have hx₀ : (0 : ℝ) ≠ x := Ne.symm (fun h => hx (Or.inl h))
      have hx₁ : (1 : ℝ) ≠ x := Ne.symm (fun h => hx (Or.inr h))
      simp [hx₀, hx₁]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280636.main) := by
  classical
  rintro ⟨⟨l, r, hr, hc, hb, hp, hn⟩⟩
  have hs : SmoothOnInterval (id : ℝ → ℝ) := smooth_interval contDiff_id
  have hinv (f g : ℝ → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
      (hd : IntervalDiffeomorphism f g) :
      Finsupp.mapDomain (pairMap f) (l id) = l id ∧ Finsupp.mapDomain (pairMap f) (r id) = r id := by
    obtain ⟨hl, hr'⟩ := hn id f hs hf
    obtain ⟨hl', hr''⟩ := hp id f g hs hd
    exact ⟨hl.symm.trans hl', hr'.symm.trans hr''⟩
  obtain ⟨lb, rb⟩ := hinv bend unbend bend_smooth bend_diffeo
  have rf := (hinv flipI flipI flipI_smooth flipI_diffeo).2
  have hi : Function.Injective (pairMap flipI) := by
    intro a b h
    apply Prod.ext
    · have hh := congrArg Prod.fst h
      change 1 - a.1 = 1 - b.1 at hh
      linarith
    · have hh := congrArg Prod.snd h
      change 1 - a.2 = 1 - b.2 at hh
      linarith
  have hrefl : r id (1,0) = r id (0,1) := by
    have h := Finsupp.mapDomain_apply hi (r id) (0,1)
    rw [rf] at h
    simpa [pairMap, flipI] using h
  have hrow := hr id hs
  have hcol := hc id hs
  rw [four _ lb] at hrow
  rw [four _ rb] at hcol
  have hrow0 : l id (0,0) + l id (0,1) = 0 := by
    simpa [Finsupp.mapDomain_add, Finsupp.single_apply] using
      congrArg (fun c : ℝ →₀ ZMod 2 => c 0) hrow
  have hcol0 : r id (0,0) + r id (0,1) = 0 := by
    simpa [Finsupp.mapDomain_add, Finsupp.single_apply, hrefl] using
      congrArg (fun c : ℝ →₀ ZMod 2 => c 0) hcol
  have hbd0 : l id (0,0) + r id (0,0) = 1 := by
    simpa [diagonalPoint, Finsupp.single_apply] using congrArg (fun c : Coefficients => c (0,0)) (hb id hs)
  have hbd1 : l id (0,1) + r id (0,1) = 0 := by
    simpa [diagonalPoint, Finsupp.single_apply] using congrArg (fun c : Coefficients => c (0,1)) (hb id hs)
  have h : (1 : ZMod 2) = 0 := calc
    1 = (l id (0,0) + r id (0,0)) + (l id (0,1) + r id (0,1)) := by rw [hbd0, hbd1, add_zero]
    _ = (l id (0,0) + l id (0,1)) + (r id (0,0) + r id (0,1)) := by abel
    _ = 0 := by rw [hrow0, hcol0, add_zero]
  exact one_ne_zero h
