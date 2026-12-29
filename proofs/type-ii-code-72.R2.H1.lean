import OMAReductions.R_type_ii_code_72_R2
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Proof of `type-ii-code-72.R2.H1` (Rains 1998 / Mallows–Sloane 1973 Extremal Bound)

Author: Xavier Butler (with AI research assistance)

Proves that every binary self-dual `[72, 36]` linear code `C ⊆ 𝔽₂⁷²` whose nonzero codewords all
have Hamming weight at least `16` contains a codeword of weight exactly `16` (covering both Type I
and Type II self-dual codes uniformly via MacWilliams duality and Rains shadow theory):

1. **Coset MacWilliams identity (`coset_macwilliams`):** For any vector `s : Fin 72 → ZMod 2` and
   weight `k`,
   `2^36 · |{c ∈ C | wt(s + c) = k}| = ∑ c ∈ C, χ(s ⬝ᵥ c) · K_k(wt(c); 72)`,
   proved directly by Fubini interchange on character sums over `𝔽₂⁷²` and `Finset.powersetCard`
   counting for the binary Krawtchouk polynomial `K_k(j; 72)`.
2. **Shadow vector (`exists_shadow_vec`):** On any binary self-dual code `C`, every codeword has even
   weight and `c ↦ (wt(c) / 2 : ZMod 2)` is `𝔽₂`-linear; extending it to `𝔽₂⁷²` yields `s` with
   `χ(s ⬝ᵥ c) = (-1)^{wt(c)/2}` for all `c ∈ C`, so `coset_macwilliams` gives nonnegative shadow
   sums `2^36 · S_k = ∑ c ∈ C, (-1)^{wt(c)/2} · K_k(wt(c); 72) ≥ 0`.
3. **Exact 9-term integer certificate:** Combining the MacWilliams identities for
   `k ∈ {0, 2, 4, 6, 8, 10, 12, 14, 16}` with `8192 · (18 · S_0 + S_4) ≥ 0` produces a weight
   function `F(j)` that vanishes identically on all even `j ∈ [18, 54]`, satisfies `F(0) < 0` and
   `F(72) < 0`, and yields `0 ≤ ∑ c ∈ C, F(wt(c)) ≤ F(0) < 0` whenever no codeword has weight `16`.
-/

namespace OMA.TypeIICode72R2H1

open Matrix OMA.S_type_ii_code_72 OMA.R_type_ii_code_72_R2

/-- Binary additive character `χ : ZMod 2 → ℤ`. -/
private def chi (a : ZMod 2) : ℤ :=
  if a = 0 then 1 else -1

private lemma chi_zero : chi 0 = 1 := rfl

private lemma chi_one : chi 1 = -1 := by decide

private lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma chi_natCast (n : ℕ) : chi (n : ZMod 2) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [chi_zero]
  | succ n ih =>
    rw [Nat.cast_succ, chi_add, ih, chi_one, pow_succ]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  funext i
  exact zmod2_add_self (v i)

/-- Support of a binary vector in `𝔽₂ⁿ`. -/
private def supp {n : ℕ} (v : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

private lemma hammingNorm_eq_card_supp {n : ℕ} (v : Fin n → ZMod 2) :
    hammingNorm v = (supp v).card := by
  rfl

private lemma dotProduct_eq_card_inter {n : ℕ} (u v : Fin n → ZMod 2) :
    u ⬝ᵥ v = (((supp u ∩ supp v).card : ℕ) : ZMod 2) := by
  unfold dotProduct supp
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  have hinter : (Finset.univ.filter fun i => u i ≠ 0) ∩ (Finset.univ.filter fun i => v i ≠ 0) =
      Finset.univ.filter (fun i => u i ≠ 0 ∧ v i ≠ 0) := by
    ext i; simp
  rw [hinter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (v i) with hv | hv <;>
    simp [hu, hv]

private lemma supp_add_eq_symmDiff {n : ℕ} (u v : Fin n → ZMod 2) :
    supp (u + v) = symmDiff (supp u) (supp v) := by
  ext i
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_symmDiff]
  rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (v i) with hv | hv <;>
    simp [hu, hv]
  decide

private lemma card_supp_add {n : ℕ} (u v : Fin n → ZMod 2) :
    (supp (u + v)).card + 2 * (supp u ∩ supp v).card = (supp u).card + (supp v).card := by
  rw [supp_add_eq_symmDiff]
  have h1 : (symmDiff (supp u) (supp v)).card + (supp u ∩ supp v).card = (supp u ∪ supp v).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_symmDiff, Finset.mem_inter] at hx1 hx2
      tauto
  have h2 := Finset.card_union_add_card_inter (supp u) (supp v)
  omega

/-- Indicator vector of a subset `S ⊆ Fin n`. -/
private def indVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

private lemma supp_indVec {n : ℕ} (S : Finset (Fin n)) : supp (indVec S) = S := by
  ext i
  simp only [supp, indVec]
  by_cases hi : i ∈ S <;> simp [hi]

private lemma indVec_supp {n : ℕ} (v : Fin n → ZMod 2) : indVec (supp v) = v := by
  funext i
  simp only [indVec, supp]
  rcases zmod2_eq_zero_or_one (v i) with hv | hv <;> simp [hv]

/-- Fast multiplicative binomial coefficient for kernel verification. -/
private def fastChooseLoop (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChooseLoop n k * (n - k) / (k + 1)

private lemma fastChooseLoop_eq_choose (n k : ℕ) : fastChooseLoop n k = n.choose k := by
  induction k with
  | zero => simp [fastChooseLoop]
  | succ k ih =>
    simp only [fastChooseLoop, ih]
    have h := Nat.choose_succ_right_eq n k
    have hpos : 0 < k + 1 := Nat.succ_pos k
    have hmul : n.choose k * (n - k) = (k + 1) * n.choose (k + 1) := by linarith
    rw [hmul, Nat.mul_div_cancel_left _ hpos]

/-- Binary Krawtchouk polynomial `K_k(j; n)` evaluated via `fastChooseLoop`. -/
private def kraw (n k j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ r * (fastChooseLoop j r : ℤ) * (fastChooseLoop (n - j) (k - r) : ℤ)

private lemma kraw_eq_choose (n k j : ℕ) :
    kraw n k j =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ r * (Nat.choose j r : ℤ) * (Nat.choose (n - j) (k - r) : ℤ) := by
  unfold kraw
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [fastChooseLoop_eq_choose, fastChooseLoop_eq_choose]

/-- Sum of `χ(x ⬝ᵥ c)` over all binary vectors `x` of Hamming weight `k` equals `K_k(wt(c); n)`. -/
private lemma sum_chi_weight_eq_kraw {n : ℕ} (k : ℕ) (c : Fin n → ZMod 2) :
    ∑ x ∈ (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun x => hammingNorm x = k),
      chi (x ⬝ᵥ c) = kraw n k (hammingNorm c) := by
  rw [kraw_eq_choose, hammingNorm_eq_card_supp]
  -- Biject weight-k vectors with k-element subsets of Fin n
  have hbij :
      ∑ x ∈ (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun x => hammingNorm x = k),
        chi (x ⬝ᵥ c) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (-1 : ℤ) ^ (S ∩ supp c).card := by
    refine Finset.sum_bij (fun x _ => supp x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩
    · intro x₁ _ x₂ _ h
      have := congrArg indVec h
      rwa [indVec_supp, indVec_supp] at this
    · intro S hS
      refine ⟨indVec S, ?_, supp_indVec S⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingNorm_eq_card_supp,
        supp_indVec]
      exact (Finset.mem_powersetCard.mp hS).2
    · intro x _
      rw [dotProduct_eq_card_inter, chi_natCast]
  rw [hbij]
  -- Partition k-subsets by r = (S ∩ supp c).card
  have hpart :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (-1 : ℤ) ^ (S ∩ supp c).card =
      ∑ r ∈ Finset.range (k + 1),
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun S => (S ∩ supp c).card = r), (-1 : ℤ) ^ (S ∩ supp c).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => (S ∩ supp c).card)]
    intro S hS
    rw [Finset.mem_range]
    have hle : (S ∩ supp c).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    omega
  rw [hpart]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hconst :
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S => (S ∩ supp c).card = r), (-1 : ℤ) ^ (S ∩ supp c).card =
      ((((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S => (S ∩ supp c).card = r)).card : ℤ) * (-1 : ℤ) ^ r := by
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])]
    simp [mul_comm]
  rw [hconst]
  -- Biject fiber with powersetCard r (supp c) ×ˢ powersetCard (k - r) (supp c)ᶜ
  have hcard :
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S => (S ∩ supp c).card = r)).card =
      Nat.choose (supp c).card r * Nat.choose (n - (supp c).card) (k - r) := by
    have hcomp_card : (supp c)ᶜ.card = n - (supp c).card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [← hcomp_card, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
    refine Finset.card_bij (fun S _ => (S ∩ supp c, S ∩ (supp c)ᶜ)) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hS.2⟩, ⟨Finset.inter_subset_right, ?_⟩⟩
      have hdisj : Disjoint (S ∩ supp c) (S ∩ (supp c)ᶜ) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).2) (Finset.mem_inter.mp hx1).2
      have hunion : (S ∩ supp c) ∪ (S ∩ (supp c)ᶜ) = S := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hS.1.2, hS.2] at hsum
      dsimp only
      omega
    · intro S₁ _ S₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      ext x
      by_cases hx : x ∈ supp c
      · have := Finset.ext_iff.mp h1 x
        simpa [hx] using this
      · have := Finset.ext_iff.mp h2 x
        simpa [hx] using this
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      have hdisj : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hxA hxB =>
          (Finset.mem_compl.mp (hAB.2.1 hxB)) (hAB.1.1 hxA)
      refine ⟨A ∪ B, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard]
        have hAB_inter : (A ∪ B) ∩ supp c = A := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxA | hxB, hxc⟩
            · exact hxA
            · exact absurd hxc (Finset.mem_compl.mp (hAB.2.1 hxB))
          · intro hxA
            exact ⟨Or.inl hxA, hAB.1.1 hxA⟩
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hAB.1.2, hAB.2.2]
          omega
        · rw [hAB_inter, hAB.1.2]
      · ext x
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxA | hxB, hxc⟩
            · exact hxA
            · exact absurd hxc (Finset.mem_compl.mp (hAB.2.1 hxB))
          · intro hxA
            exact ⟨Or.inl hxA, hAB.1.1 hxA⟩
        · simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
          constructor
          · rintro ⟨hxA | hxB, hxc⟩
            · exact absurd (hAB.1.1 hxA) hxc
            · exact hxB
          · intro hxB
            exact ⟨Or.inr hxB, Finset.mem_compl.mp (hAB.2.1 hxB)⟩
  rw [hcard]
  push_cast
  ring

/-- Every binary self-dual `[n, d]` code has cardinality `2^d`. -/
private lemma card_code_eq {n d : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C]
    (hdim : Module.finrank (ZMod 2) C = d) :
    Fintype.card C = 2 ^ d := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := C)
  rw [ZMod.card, hdim] at h
  exact h

/-- Character orthogonality on a self-dual `[n, d]` binary code. -/
private lemma sum_chi_code {n d : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C]
    [DecidablePred (· ∈ C)]
    (hsd : IsSelfDual C) (hdim : Module.finrank (ZMod 2) C = d) (x : Fin n → ZMod 2) :
    ∑ c : C, chi (x ⬝ᵥ c.1) = if x ∈ C then (2 : ℤ) ^ d else 0 := by
  by_cases hx : x ∈ C
  · rw [if_pos hx]
    have hzero : ∀ c : C, chi (x ⬝ᵥ c.1) = 1 := fun c => by
      have hdot : x ⬝ᵥ c.1 = 0 := (hsd c.1).mp c.2 x hx
      rw [hdot, chi_zero]
    simp [hzero, card_code_eq C hdim]
  · rw [if_neg hx]
    have hnot : ¬ ∀ u ∈ C, u ⬝ᵥ x = 0 := fun h => hx ((hsd x).mpr h)
    push Not at hnot
    obtain ⟨u, huC, hux⟩ := hnot
    have hxu1 : x ⬝ᵥ u = 1 := by
      rw [dotProduct_comm]
      rcases zmod2_eq_zero_or_one (u ⬝ᵥ x) with h0 | h1
      · exact absurd h0 hux
      · exact h1
    let e : C ≃ C := Equiv.addRight ⟨u, huC⟩
    have hshift : ∑ c : C, chi (x ⬝ᵥ c.1) = ∑ c : C, chi (x ⬝ᵥ (e c).1) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    have hneg : ∑ c : C, chi (x ⬝ᵥ (e c).1) = -(∑ c : C, chi (x ⬝ᵥ c.1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      change chi (x ⬝ᵥ (c.1 + u)) = -chi (x ⬝ᵥ c.1)
      rw [dotProduct_add, chi_add, hxu1, chi_one]
      ring
    linarith

/-- Unified coset MacWilliams identity for a self-dual `[n, d]` binary code. -/
private lemma coset_macwilliams {n d : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C]
    [DecidablePred (· ∈ C)]
    (hsd : IsSelfDual C) (hdim : Module.finrank (ZMod 2) C = d)
    (s : Fin n → ZMod 2) (k : ℕ) :
    (2 : ℤ) ^ d * ((Finset.univ.filter (fun c : C => hammingNorm (s + c.1) = k)).card : ℤ) =
      ∑ c : C, chi (s ⬝ᵥ c.1) * kraw n k (hammingNorm c.1) := by
  let Xk := (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun x => hammingNorm x = k)
  have h1 :
      ∑ x ∈ Xk, ∑ c : C, chi ((s + x) ⬝ᵥ c.1) =
        (2 : ℤ) ^ d * ((Finset.univ.filter (fun c : C => hammingNorm (s + c.1) = k)).card : ℤ) := by
    have hinner : ∀ x ∈ Xk, ∑ c : C, chi ((s + x) ⬝ᵥ c.1) = if s + x ∈ C then (2 : ℤ) ^ d else 0 :=
      fun x _ => sum_chi_code C hsd hdim (s + x)
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard : (Xk.filter (fun x => s + x ∈ C)).card =
        (Finset.univ.filter (fun c : C => hammingNorm (s + c.1) = k)).card := by
      refine Finset.card_bij (fun x hx => ⟨s + x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hss : s + (s + x) = x := by rw [← add_assoc, vec_add_self, zero_add]
        rw [hss]
        exact (Finset.mem_filter.mp hx.1).2
      · intro x₁ _ x₂ _ h
        have h' : s + x₁ = s + x₂ := congrArg Subtype.val h
        have h1' : s + (s + x₁) = s + (s + x₂) := congrArg (s + ·) h'
        rwa [← add_assoc, vec_add_self, zero_add, ← add_assoc, vec_add_self, zero_add] at h1'
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hss : s + (s + c.1) = c.1 := by rw [← add_assoc, vec_add_self, zero_add]
        refine ⟨s + c.1, ?_, Subtype.ext hss⟩
        simp only [Finset.mem_filter, Xk, Finset.mem_univ, true_and, hss]
        exact ⟨hc, c.2⟩
    rw [hcard]
  have h2 :
      ∑ x ∈ Xk, ∑ c : C, chi ((s + x) ⬝ᵥ c.1) =
        ∑ c : C, chi (s ⬝ᵥ c.1) * kraw n k (hammingNorm c.1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsplit : ∀ x ∈ Xk, chi ((s + x) ⬝ᵥ c.1) = chi (s ⬝ᵥ c.1) * chi (x ⬝ᵥ c.1) := fun x _ => by
      rw [add_dotProduct, chi_add]
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, sum_chi_weight_eq_kraw]
  exact h1.symm.trans h2

/-- Every codeword in a binary self-dual code has even Hamming weight. -/
private lemma even_hammingNorm_of_mem {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hsd : IsSelfDual C) {c : Fin n → ZMod 2} (hc : c ∈ C) :
    Even (hammingNorm c) := by
  have hdot : c ⬝ᵥ c = 0 := (hsd c).mp hc c hc
  rw [dotProduct_eq_card_inter, Finset.inter_self, ← hammingNorm_eq_card_supp] at hdot
  have h2 : 2 ∣ hammingNorm c := (ZMod.natCast_eq_zero_iff _ _).mp hdot
  exact even_iff_two_dvd.mpr h2

/-- The all-ones vector lies in every binary self-dual code. -/
private lemma ones_mem_selfDual {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hsd : IsSelfDual C) :
    (fun _ : Fin n => (1 : ZMod 2)) ∈ C := by
  rw [hsd]
  intro u hu
  have hev := even_hammingNorm_of_mem C hsd hu
  have hdot : u ⬝ᵥ (fun _ : Fin n => (1 : ZMod 2)) = ((hammingNorm u : ℕ) : ZMod 2) := by
    rw [dotProduct_eq_card_inter, hammingNorm_eq_card_supp]
    congr 2
    ext i
    simp [supp]
  rw [hdot, ZMod.natCast_eq_zero_iff]
  exact even_iff_two_dvd.mp hev

/-- Complementing by the all-ones vector maps weight `w` to weight `n - w`. -/
private lemma hammingNorm_add_ones {n : ℕ} (c : Fin n → ZMod 2) :
    hammingNorm (c + fun _ => (1 : ZMod 2)) = n - hammingNorm c := by
  rw [hammingNorm_eq_card_supp, hammingNorm_eq_card_supp]
  have hcompl : supp (c + fun _ => (1 : ZMod 2)) = (supp c)ᶜ := by
    ext i
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_compl]
    rcases zmod2_eq_zero_or_one (c i) with h | h <;> simp [h]
    decide
  rw [hcompl, Finset.card_compl, Fintype.card_fin]

/-- Existence of a shadow vector `s` with `s ⬝ᵥ c = (wt(c) / 2 : ZMod 2)` for all `c ∈ C`. -/
private lemma exists_shadow_vec (C : Submodule (ZMod 2) (Fin 72 → ZMod 2))
    (hsd : IsSelfDual C) :
    ∃ s : Fin 72 → ZMod 2, ∀ c : C, chi (s ⬝ᵥ c.1) = if 4 ∣ hammingNorm c.1 then 1 else -1 := by
  let φ : C →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun c => ((hammingNorm c.1 / 2 : ℕ) : ZMod 2)
      map_add' := fun u v => by
        have huv_dot : u.1 ⬝ᵥ v.1 = 0 := (hsd v.1).mp v.2 u.1 u.2
        rw [dotProduct_eq_card_inter] at huv_dot
        have h2inter : 2 ∣ (supp u.1 ∩ supp v.1).card := (ZMod.natCast_eq_zero_iff _ _).mp huv_dot
        have h2u : 2 ∣ (supp u.1).card :=
          even_iff_two_dvd.mp (by rw [← hammingNorm_eq_card_supp]; exact even_hammingNorm_of_mem C hsd u.2)
        have h2v : 2 ∣ (supp v.1).card :=
          even_iff_two_dvd.mp (by rw [← hammingNorm_eq_card_supp]; exact even_hammingNorm_of_mem C hsd v.2)
        have h2uv : 2 ∣ (supp (u.1 + v.1)).card :=
          even_iff_two_dvd.mp (by rw [← hammingNorm_eq_card_supp]; exact even_hammingNorm_of_mem C hsd (C.add_mem u.2 v.2))
        have hcard := card_supp_add u.1 v.1
        obtain ⟨a, ha⟩ := h2u
        obtain ⟨b, hb⟩ := h2v
        obtain ⟨d, hd⟩ := h2uv
        obtain ⟨e, he⟩ := h2inter
        have hhalf : d + 2 * e = a + b := by omega
        change ((hammingNorm (u.1 + v.1) / 2 : ℕ) : ZMod 2) =
          ((hammingNorm u.1 / 2 : ℕ) : ZMod 2) + ((hammingNorm v.1 / 2 : ℕ) : ZMod 2)
        rw [hammingNorm_eq_card_supp, hammingNorm_eq_card_supp, hammingNorm_eq_card_supp,
          ha, hb, hd]
        have hda : 2 * d / 2 = d := by omega
        have hab : 2 * a / 2 = a := by omega
        have hbb : 2 * b / 2 = b := by omega
        rw [hda, hab, hbb, ← Nat.cast_add]
        have hmod : (d : ZMod 2) + ((2 * e : ℕ) : ZMod 2) = ((a + b : ℕ) : ZMod 2) := by
          rw [← Nat.cast_add, hhalf]
        have h2e : ((2 * e : ℕ) : ZMod 2) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact dvd_mul_right 2 e
        rw [h2e, add_zero] at hmod
        exact hmod
      map_smul' := fun r c => by
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · simp [hammingNorm_zero]
        · simp }
  obtain ⟨Φ, hΦ⟩ := φ.exists_extend
  refine ⟨fun i => Φ (Pi.single i 1), fun c => ?_⟩
  have hdot : (fun i => Φ (Pi.single i 1)) ⬝ᵥ c.1 = φ c := by
    have hdecomp : c.1 = ∑ i : Fin 72, c.1 i • Pi.single i (1 : ZMod 2) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h1 : Φ c.1 = (fun i => Φ (Pi.single i 1)) ⬝ᵥ c.1 := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← h1]
    exact LinearMap.congr_fun hΦ c
  rw [hdot]
  change chi ((hammingNorm c.1 / 2 : ℕ) : ZMod 2) = if 4 ∣ hammingNorm c.1 then 1 else -1
  have hev : 2 ∣ hammingNorm c.1 := even_iff_two_dvd.mp (even_hammingNorm_of_mem C hsd c.2)
  obtain ⟨m, hm⟩ := hev
  rw [hm]
  have hm2 : 2 * m / 2 = m := by omega
  rw [hm2, chi_natCast]
  by_cases h4 : 4 ∣ 2 * m
  · rw [if_pos h4]
    have h2m : Even m := even_iff_two_dvd.mpr (by obtain ⟨t, ht⟩ := h4; exact ⟨t, by omega⟩)
    exact Even.neg_one_pow h2m
  · rw [if_neg h4]
    have hodd : Odd m := Nat.not_even_iff_odd.mp fun he => h4 (by
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp he; exact ⟨t, by omega⟩)
    exact Odd.neg_one_pow hodd

/-- The 9 exact integer multipliers `λ_k` for `k ∈ {0, 2, 4, 6, 8, 10, 12, 14, 16}`. -/
private def lamList : List (ℕ × ℤ) :=
  [(0, 176121), (2, 56524), (4, 16032), (6, 3828), (8, 691),
   (10, 62), (12, -12), (14, -6), (16, -1)]

/-- Combined MacWilliams + shadow weight function `F(j)`. -/
private def certF (j : ℕ) : ℤ :=
  (lamList.map (fun p => p.2 * (kraw 72 p.1 j - if j = p.1 then (2 : ℤ) ^ 36 else 0))).sum +
    8192 * (if 4 ∣ j then (1 : ℤ) else -1) * (18 * kraw 72 0 j + kraw 72 4 j)

private lemma certF_zero : certF 0 = -18154414443331584 := by decide

private lemma certF_72 : certF 72 = -6051471481110528 := by decide

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allPow2 d lo p && allPow2 d (lo + 2 ^ d) p

private lemma allPow2_sound :
    ∀ (d lo : ℕ) (p : ℕ → Bool), allPow2 d lo p = true →
      ∀ x, lo ≤ x → x < lo + 2 ^ d → p x = true
  | 0, lo, p, hall, x, hlo, hhi => by
    have : x = lo := by omega
    subst this
    exact hall
  | d + 1, lo, p, hall, x, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at hall
    by_cases hx : x < lo + 2 ^ d
    · exact allPow2_sound d lo p hall.1 x hlo hx
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact allPow2_sound d (lo + 2 ^ d) p hall.2 x (by omega) (by omega)

private lemma certF_mid_all :
    allPow2 5 9 (fun t => if t ≤ 27 then decide (certF (2 * t) = 0) else true) = true := by
  decide

private lemma certF_eq_zero_mid {j : ℕ} (hev : Even j) (hlo : 18 ≤ j) (hhi : j ≤ 54) :
    certF j = 0 := by
  obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hev
  have h := allPow2_sound 5 9 _ certF_mid_all t (by omega) (by omega)
  have ht27 : t ≤ 27 := by omega
  simp only [ht27, ↓reduceIte, decide_eq_true_eq] at h
  exact h

/-- Main positivity bound: `0 ≤ ∑ c : C, certF (hammingNorm c.1)` for any self-dual `[72, 36]` code. -/
private lemma sum_certF_nonneg (C : Submodule (ZMod 2) (Fin 72 → ZMod 2)) [Fintype C]
    [DecidablePred (· ∈ C)]
    (hsd : IsSelfDual C) (hdim : Module.finrank (ZMod 2) C = 36) :
    0 ≤ ∑ c : C, certF (hammingNorm c.1) := by
  obtain ⟨s, hs⟩ := exists_shadow_vec C hsd
  -- MacWilliams equation for each k: ∑ c, (kraw 72 k (wt c) - if wt c = k then 2^36 else 0) = 0
  have hMW : ∀ k : ℕ,
      ∑ c : C, (kraw 72 k (hammingNorm c.1) - if hammingNorm c.1 = k then (2 : ℤ) ^ 36 else 0) = 0 := by
    intro k
    have h0 := coset_macwilliams C hsd hdim 0 k
    simp only [zero_add, zero_dotProduct, chi_zero, one_mul] at h0
    rw [Finset.sum_sub_distrib, ← h0]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    ring
  -- Shadow nonnegativity for k = 0 and k = 4
  have hS : ∀ k : ℕ, 0 ≤ ∑ c : C, (if 4 ∣ hammingNorm c.1 then (1 : ℤ) else -1) * kraw 72 k (hammingNorm c.1) := by
    intro k
    have hsk := coset_macwilliams C hsd hdim s k
    have heq : ∑ c : C, (if 4 ∣ hammingNorm c.1 then (1 : ℤ) else -1) * kraw 72 k (hammingNorm c.1) =
        ∑ c : C, chi (s ⬝ᵥ c.1) * kraw 72 k (hammingNorm c.1) :=
      Finset.sum_congr rfl fun c _ => by rw [hs c]
    rw [heq, ← hsk]
    positivity
  -- Expand ∑ c : C, certF (hammingNorm c.1)
  have hexp :
      ∑ c : C, certF (hammingNorm c.1) =
        (lamList.map (fun p => p.2 *
          ∑ c : C, (kraw 72 p.1 (hammingNorm c.1) - if hammingNorm c.1 = p.1 then (2 : ℤ) ^ 36 else 0))).sum +
        8192 * (18 * (∑ c : C, (if 4 ∣ hammingNorm c.1 then (1 : ℤ) else -1) * kraw 72 0 (hammingNorm c.1)) +
          (∑ c : C, (if 4 ∣ hammingNorm c.1 then (1 : ℤ) else -1) * kraw 72 4 (hammingNorm c.1))) := by
    have hterm : ∀ c : C,
        certF (hammingNorm c.1) =
          (lamList.map (fun p => p.2 *
            (kraw 72 p.1 (hammingNorm c.1) - if hammingNorm c.1 = p.1 then (2 : ℤ) ^ 36 else 0))).sum +
          (8192 * (18 * ((if 4 ∣ hammingNorm c.1 then (1 : ℤ) else -1) * kraw 72 0 (hammingNorm c.1)) +
            ((if 4 ∣ hammingNorm c.1 then (1 : ℤ) else -1) * kraw 72 4 (hammingNorm c.1)))) := fun c => by
      unfold certF
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    congr 1
    · simp only [lamList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have hmw_sum : (lamList.map (fun p => p.2 *
      ∑ c : C, (kraw 72 p.1 (hammingNorm c.1) - if hammingNorm c.1 = p.1 then (2 : ℤ) ^ 36 else 0))).sum = 0 := by
    simp only [lamList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hMW,
      mul_zero, add_zero]
  rw [hmw_sum, zero_add]
  have hS0 := hS 0
  have hS4 := hS 4
  linarith

private lemma sum_le_at_zero {α : Type*} [Fintype α] [DecidableEq α] [Zero α]
    (f : α → ℤ) (h : ∀ a : α, a ≠ 0 → f a ≤ 0) :
    ∑ a : α, f a ≤ f 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : α))]
  have hrest : ∑ a ∈ Finset.univ.erase (0 : α), f a ≤ 0 :=
    Finset.sum_nonpos fun a ha => h a (Finset.ne_of_mem_erase ha)
  linarith

end OMA.TypeIICode72R2H1

theorem OMA.solution : OMA.R_type_ii_code_72_R2.H1 := by
  intro C hsd hdim hmin
  let _ : DecidablePred (· ∈ C) := Classical.decPred _
  let _ : Fintype C := Subtype.fintype (· ∈ C)
  by_contra hno16
  push Not at hno16
  have hge18 : ∀ c ∈ C, c ≠ 0 → 18 ≤ hammingNorm c := by
    intro c hc hne
    have h16 := hmin c hc hne
    have hne16 := hno16 c hc hne
    have hev := OMA.TypeIICode72R2H1.even_hammingNorm_of_mem C hsd hc
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hev
    omega
  have hones : (fun _ : Fin 72 => (1 : ZMod 2)) ∈ C :=
    OMA.TypeIICode72R2H1.ones_mem_selfDual C hsd
  have hnonpos : ∀ c : C, c ≠ 0 → OMA.TypeIICode72R2H1.certF (hammingNorm c.1) ≤ 0 := by
    intro c hcne
    have hc1ne : c.1 ≠ 0 := fun h => hcne (Subtype.ext h)
    by_cases h1 : c.1 = fun _ : Fin 72 => (1 : ZMod 2)
    · have hwt : hammingNorm c.1 = 72 := by
        rw [h1, OMA.TypeIICode72R2H1.hammingNorm_eq_card_supp]
        have : OMA.TypeIICode72R2H1.supp (fun _ : Fin 72 => (1 : ZMod 2)) = Finset.univ := by
          ext i; simp [OMA.TypeIICode72R2H1.supp]
        rw [this, Finset.card_univ, Fintype.card_fin]
      rw [hwt, OMA.TypeIICode72R2H1.certF_72]
      omega
    · have hcomp_ne : c.1 + (fun _ : Fin 72 => (1 : ZMod 2)) ≠ 0 := by
        intro heq
        apply h1
        have hadd := congrArg (· + fun _ : Fin 72 => (1 : ZMod 2)) heq
        rw [add_assoc, OMA.TypeIICode72R2H1.vec_add_self, add_zero, zero_add] at hadd
        exact hadd
      have hcomp_mem : c.1 + (fun _ : Fin 72 => (1 : ZMod 2)) ∈ C := C.add_mem c.2 hones
      have hcomp_ge := hge18 _ hcomp_mem hcomp_ne
      rw [OMA.TypeIICode72R2H1.hammingNorm_add_ones] at hcomp_ge
      have hwt_le : hammingNorm c.1 ≤ 54 := by omega
      have hwt_ge := hge18 c.1 c.2 hc1ne
      have hev := OMA.TypeIICode72R2H1.even_hammingNorm_of_mem C hsd c.2
      rw [OMA.TypeIICode72R2H1.certF_eq_zero_mid hev hwt_ge hwt_le]
  have hsum_nonneg := OMA.TypeIICode72R2H1.sum_certF_nonneg C hsd hdim
  have hsum_le : ∑ c : C, OMA.TypeIICode72R2H1.certF (hammingNorm c.1) ≤
      OMA.TypeIICode72R2H1.certF (hammingNorm (0 : C).1) :=
    OMA.TypeIICode72R2H1.sum_le_at_zero (fun c : C => OMA.TypeIICode72R2H1.certF (hammingNorm c.1))
      hnonpos
  have hwt0 : hammingNorm (0 : C).1 = 0 := hammingNorm_zero
  rw [hwt0, OMA.TypeIICode72R2H1.certF_zero] at hsum_le
  linarith
