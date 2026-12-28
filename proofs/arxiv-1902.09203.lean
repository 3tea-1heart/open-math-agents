import OMAStatements.S_arxiv_1902_09203
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Sign

/-!
The compact polynomial family `G s` (fast variable x, slow variables u, v) has a single
fold, at the origin. All its positive rescalings have the same codimension, but the printed
quantity W equals 24s² − 6s, so `G 1` has exactly one listed subtype while `G (1/4)` has
none. This contradicts the published characterization of codimension one.
-/

namespace OMA.S_arxiv_1902_09203

open Jets Classification

noncomputable section

def G (s : ℝ) : Field := fun p => s * (p.2.2 - (p.1 + p.2.1) ^ 3 - p.2.1 ^ 2 * (p.1 + p.2.1))

theorem jets (s : ℝ) :
    (∀ p, dx (G s) p = -s * (3 * (p.1 + p.2.1) ^ 2 + p.2.1 ^ 2) ∧ dv (G s) p = s) ∧
    du (G s) 0 = 0 ∧ dx (dx (G s)) 0 = 0 ∧ dx (dx (dx (G s))) 0 = -6 * s ∧
    du (dx (G s)) 0 = 0 ∧ du (du (dx (G s))) 0 = -8 * s ∧ du (dx (dx (G s))) 0 = -6 * s := by
  simp (disch := fun_prop) [dx, du, dv, G, deriv_fun_pow, deriv_fun_mul, deriv_fun_sub,
    deriv_fun_add]
  ring_nf
  simp

theorem W {s : ℝ} (hs : 0 < s) : publishedW (G s) 0 = 24 * s ^ 2 - 6 * s := by
  simp [publishedW, slowHessAlong, unitPerp, gradY, perp, dot, jets, Real.sqrt_mul_self hs.le,
    hs.ne', neg_div]
  ring

def cyl : Region where
  fastDef x := x ^ 2 - 16
  slowDef y := y.1 ^ 2 + y.2 ^ 2 - 1
  smoothFast := by fun_prop
  smoothSlow := by fun_prop
  compactFast := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const)
    fun x (h : x ^ 2 - 16 ≤ 0) => abs_le_of_sq_le_sq' (by linarith) (by norm_num)
  compactSlow := (isCompact_Icc (a := (-1 : Plane)) (b := 1)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun y (h : y.1 ^ 2 + y.2 ^ 2 - 1 ≤ 0) =>
    have a := abs_le_of_sq_le_sq' (a := y.1) (b := 1) (by nlinarith [sq_nonneg y.2]) zero_le_one
    have b := abs_le_of_sq_le_sq' (a := y.2) (b := 1) (by nlinarith [sq_nonneg y.1]) zero_le_one
    ⟨⟨a.1, b.1⟩, a.2, b.2⟩
  hasFastInterior := ⟨0, by norm_num⟩
  hasSlowInterior := ⟨0, by norm_num⟩
  regularFast x h hx := by simp_all
  regularSlow y h hy := by simp_all [Prod.ext_iff]

theorem mem {s : ℝ} (hs : 0 < s) {y p} (h : p ∈ cofold cyl (G s) y) : p = 0 ∧ y = 0 := by
  obtain ⟨x, u, v⟩ := p
  obtain ⟨-, rfl, hg, hx⟩ := h
  simp [G, jets, hs.ne'] at hg hx
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 hx
  simp at h1 h2
  subst h2
  simp_all

theorem adm {s : ℝ} (hs : 0 < s) : Admissible cyl (G s) := by
  refine ⟨by unfold G; fun_prop, fun x (hx : x ^ 2 - 16 = 0) y (hy : y.1 ^ 2 + y.2 ^ 2 - 1 ≤ 0) =>
    ?_, fun x hx y hy hg h => ?_⟩
  · have h1 : 12 ≤ x * (x + y.1) := by nlinarith [sq_nonneg (x + 4 * y.1), sq_nonneg y.2]
    have h2 : 8 ≤ (x + y.1) ^ 2 + y.1 ^ 2 := by nlinarith [sq_nonneg (x + 4 * y.1), sq_nonneg y.2]
    have h3 : x * y.2 ≤ 4 := by nlinarith [sq_nonneg (x - 4 * y.2), sq_nonneg y.1]
    simp [cyl, G]
    nlinarith [mul_le_mul h1 h2 (by norm_num) (by linarith)]
  · obtain ⟨-, rfl⟩ := mem hs (p := (x, y)) ⟨⟨hx, hy.le⟩, rfl, hg, h⟩
    norm_num [cyl] at hy

theorem rows {s : ℝ} (hs : 0 < s) {y k} (h : sourceRow cyl (G s) y k) :
    y = 0 ∧ publishedW (G s) 0 ≠ 0 ∧ ∃ c, k = .cuspTangency c ∧ cuspSigns (G s) 0 c := by
  have two : (cofold cyl (G s) y).Subsingleton := fun a ha b hb =>
    (mem hs ha).1.trans (mem hs hb).1.symm
  cases k with
  | foldTangency i =>
    obtain ⟨p, -, hg, -⟩ := h
    simp [gradY, Prod.ext_iff, jets, hs.ne'] at hg
  | cuspTangency c =>
    obtain ⟨p, hp, -, -, hw, hc⟩ := h
    obtain ⟨rfl, hy⟩ := mem hs (hp.ge rfl)
    exact ⟨hy, hw, c, rfl, hc⟩
  | swallowtail =>
    obtain ⟨p, hp, -, hz, -⟩ := h
    obtain ⟨rfl, -⟩ := mem hs (hp.ge rfl)
    simp [jets, hs.ne'] at hz
  | foldFold i | cuspFold i =>
    obtain ⟨p, q, ⟨n, e⟩, -⟩ := h
    exact (n (two (e ▸ .inl rfl) (e ▸ .inr rfl))).elim
  | tripleFold i =>
    obtain ⟨p, q, r, ⟨n, -, -, e⟩, -⟩ := h
    exact (n (two (e ▸ .inl rfl) (e ▸ .inr (.inl rfl)))).elim

theorem listed : ExactlyOneListed cyl (G 1) := by
  have h0 : cofold cyl (G 1) 0 = {0} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨by constructor <;> norm_num [cyl, Region.M, Region.N], rfl, by simp [G], by simp [jets]⟩,
      fun p h => (mem one_pos h).1⟩
  have hd : dx (dx (G 1)) 0 = 0 ∧ dot (perp (gradY (G 1) 0)) (gradY (dx (G 1)) 0) = 0 := by
    simp [dot, perp, gradY, jets]
  have hc : cuspSigns (G 1) 0 .stableLips := by norm_num [cuspSigns, W, jets]
  refine ⟨⟨(0, .cuspTangency .stableLips), ⟨0, h0, hd.1, hd.2, hc.1.ne', hc⟩, ?_⟩,
    0, ⟨0, h0 ▸ rfl, .inr (.inl hd)⟩, fun z ⟨p, hp, _⟩ => (mem one_pos hp).2⟩
  rintro ⟨y, k⟩ h
  obtain ⟨rfl, -, c, rfl, hc'⟩ := rows one_pos h
  cases c <;> norm_num [cuspSigns, W, jets] at hc'
  rfl

theorem versal {g k} {a : ℝ} (ha : a ≠ 0) (h : HasVersal cyl g k) : HasVersal cyl (a • g) k := by
  obtain ⟨F, ⟨hF, h0⟩, h⟩ := h
  refine ⟨a • F, ⟨hF.const_smul a, fun p hp => congrArg (a • ·) (h0 p hp)⟩, fun r H ⟨hH, h1⟩ => ?_⟩
  obtain ⟨b, hb⟩ := h r (a⁻¹ • H)
    ⟨hH.const_smul a⁻¹, fun p hp => (congrArg (a⁻¹ • ·) (h1 p hp)).trans (inv_smul_smul₀ ha _)⟩
  exact ⟨b, fun t ht p hp => ((inv_smul_eq_iff₀ ha).1 (hb t ht p hp)).trans (mul_smul_comm _ _ _).symm⟩

end

end OMA.S_arxiv_1902_09203

open OMA.S_arxiv_1902_09203 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1902_09203.main) :=
  fun h => by
    have e : G (1 / 4) = (1 / 4 : ℝ) • G 1 := by
      ext
      simp [G]
    obtain ⟨h1, h0⟩ := (h cyl _ (adm one_pos)).1.2 listed
    refine absurd ((h cyl _ (adm (by norm_num : (0 : ℝ) < 1 / 4))).1.1 ?_)
      fun ⟨⟨_, h, _⟩, _⟩ => (rows (by norm_num) h).2.1 (by norm_num [W])
    rw [e]
    exact ⟨versal (by norm_num) h1,
      fun h => h0 (by simpa [smul_smul] using versal (four_ne_zero' ℝ) h)⟩
