import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1
import Mathlib

namespace OMA_Helpers
open Finset
open scoped Pointwise

def P (A : Finset ℤ) (d : ℤ) : Finset (ℤ × ℤ) := (A ×ˢ A).filter fun p => p.1 - p.2 = d
def S (A : Finset ℤ) (x : ℤ) : Finset ℤ := A.filter fun a => a - x ∈ A

lemma sum_S (A : Finset ℤ) : ∑ x ∈ A - A, (S A x).card = A.card ^ 2 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := A ×ˢ A) (t := A - A)
    (f := fun p => p.1 - p.2) (by
      intro p hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp
      exact Finset.mem_coe.2 (Finset.sub_mem_sub hp.1 hp.2))
  rw [Finset.card_product] at h
  rw [sq, h]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.card_bij (fun a _ => (a, a - x)) ?_ ?_ ?_
  · intro a ha
    simp only [S, Finset.mem_filter] at ha
    simp [ha.1, ha.2]
  · intro a _ b _ hab
    exact (Prod.mk.inj hab).1
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨a, ?_, ?_⟩
    · simp only [S, Finset.mem_filter]
      refine ⟨hp.1.1, ?_⟩
      rw [← hp.2]; simpa using hp.1.2
    · rw [← hp.2]; simp

lemma energy_le (A : Finset ℤ) : Finset.addEnergy A A ≤ ∑ x ∈ A - A, (S A x).card ^ 2 := by
  unfold Finset.addEnergy
  rw [Finset.card_eq_sum_card_fiberwise (t := A - A) (f := fun p => p.1.1 - p.2.2)]
  · refine Finset.sum_le_sum fun x _ => ?_
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p => (p.1.1, p.1.2)) ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Set.mem_setOf_eq] at hp
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩ := hp
      simp only [Finset.mem_coe, Finset.mem_product, S, Finset.mem_filter]
      refine ⟨⟨h1, ?_⟩, h2, ?_⟩
      · rwa [show a - x = d by omega]
      · rwa [show b - x = c by omega]
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hp' h
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Set.mem_setOf_eq] at hp hp'
      simp only [Prod.mk.injEq] at h ⊢
      omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp
    exact Finset.mem_coe.2 (Finset.sub_mem_sub hp.1.1.1 hp.1.2.2)

lemma bad_le (A : Finset ℤ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ x ∈ A - A, ((((S A x) ×ˢ (S A x)).filter
      fun p => ((P A (p.1 - p.2)).card : ℝ) < t).card : ℝ) ≤ (A.card : ℝ) ^ 2 * t := by
  classical
  have e : ∀ x ∈ A - A, (((S A x) ×ˢ (S A x)).filter
      fun p => ((P A (p.1 - p.2)).card : ℝ) < t) =
      ((A ×ˢ A).filter fun p => ((P A (p.1 - p.2)).card : ℝ) < t).bipartiteAbove
        (fun x p => p.1 - x ∈ A ∧ p.2 - x ∈ A) x := by
    intro x _
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_bipartiteAbove]
    tauto
  rw [Finset.sum_congr rfl fun x hx => by rw [e x hx]]
  rw [← Nat.cast_sum, Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, Nat.cast_sum]
  calc _ ≤ ∑ p ∈ (A ×ˢ A).filter (fun p => ((P A (p.1 - p.2)).card : ℝ) < t), t := by
        refine Finset.sum_le_sum fun p hp => ?_
        refine le_trans ?_ (Finset.mem_filter.1 hp).2.le
        refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x => (p.1 - x, p.2 - x)) ?_ ?_)
        · intro x hx
          have hx := (Finset.mem_bipartiteBelow _).1 (Finset.mem_coe.1 hx)
          simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
          exact ⟨hx.2, by ring⟩
        · intro x _ y _ h
          simp only [Prod.mk.injEq] at h
          omega
    _ ≤ (A.card : ℝ) ^ 2 * t := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ ht
        rw [sq, ← Nat.cast_mul, ← Finset.card_product]
        exact Nat.cast_le.2 (Finset.card_filter_le _ _)

def N (A : Finset ℤ) (d : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => (q.1.1 - q.1.2) - (q.2.1 - q.2.2) = d

lemma N_lower (A G : Finset ℤ) (a a' : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (h1 : ∀ b ∈ G, t ≤ (P A (a - b)).card) (h2 : ∀ b ∈ G, t ≤ (P A (a' - b)).card) :
    (G.card : ℝ) * t ^ 2 ≤ (N A (a - a')).card := by
  have h : (G.sigma fun b => P A (a - b) ×ˢ P A (a' - b)).card ≤ (N A (a - a')).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.2) ?_ ?_
    · rintro ⟨b, ⟨⟨p, q⟩, ⟨r, s⟩⟩⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, P, Finset.mem_product, Finset.mem_filter] at hp
      simp only [Finset.mem_coe, N, Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨hp.2.1.1, hp.2.2.1⟩, ?_⟩
      omega
    · rintro ⟨b, ⟨⟨p, q⟩, ⟨r, s⟩⟩⟩ hp ⟨b', ⟨⟨p', q'⟩, ⟨r', s'⟩⟩⟩ hp' h
      simp only [Finset.mem_coe, Finset.mem_sigma, P, Finset.mem_product, Finset.mem_filter] at hp hp'
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      obtain rfl : b = b' := by omega
      rfl
  refine le_trans ?_ (Nat.cast_le.2 h)
  rw [Finset.card_sigma, Nat.cast_sum, ← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun b hb => ?_
  rw [Finset.card_product, Nat.cast_mul, sq]
  exact mul_le_mul (h1 b hb) (h2 b hb) ht (Nat.cast_nonneg _)

lemma N_sum (A D : Finset ℤ) : ∑ d ∈ D, ((N A d).card : ℝ) ≤ (A.card : ℝ) ^ 4 := by
  classical
  rw [← Nat.cast_sum, ← Finset.card_biUnion]
  · have : (D.biUnion (N A)).card ≤ ((A ×ˢ A) ×ˢ (A ×ˢ A)).card :=
      Finset.card_le_card (Finset.biUnion_subset.2 fun d _ => Finset.filter_subset _ _)
    refine (Nat.cast_le.2 this).trans (le_of_eq ?_)
    simp only [Finset.card_product]
    push_cast; ring
  · intro x _ y _ hxy
    refine Finset.disjoint_left.2 fun q hq hq' => hxy ?_
    exact (Finset.mem_filter.1 hq).2.symm.trans (Finset.mem_filter.1 hq').2

lemma bsg (A : Finset ℤ) (δ : ℝ) (hδ : 0 < δ) (hA : A.Nonempty)
    (h : δ * (A.card : ℝ) ^ 3 ≤ Finset.addEnergy A A) :
    ∃ B ⊆ A, B.Nonempty ∧ δ * A.card / 4 ≤ B.card ∧
      ((B - B).card : ℝ) ≤ 4096 / δ ^ 4 * B.card := by
  classical
  have hn : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have h1 : ∑ x ∈ A - A, ((S A x).card : ℝ) = (A.card : ℝ) ^ 2 := by exact_mod_cast sum_S A
  set n : ℝ := (A.card : ℝ) with hndef
  set t : ℝ := δ * n / 16 with ht
  have ht0 : 0 < t := by positivity
  let bad : ℤ → Finset (ℤ × ℤ) := fun x => ((S A x) ×ˢ (S A x)).filter
      fun p => ((P A (p.1 - p.2)).card : ℝ) < t
  have h2 : (Finset.addEnergy A A : ℝ) ≤ ∑ x ∈ A - A, ((S A x).card : ℝ) ^ 2 := by
    exact_mod_cast energy_le A
  have h3 : ∑ x ∈ A - A, ((bad x).card : ℝ) ≤ n ^ 2 * t := bad_le A t ht0.le
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ A - A, 8 * ((bad x).card : ℝ) + δ * n / 2 * (S A x).card
      ≤ ((S A x).card : ℝ) ^ 2 := by
    refine Finset.exists_le_of_sum_le (hA.sub hA) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
    have : 8 * (n ^ 2 * t) + δ * n / 2 * n ^ 2 = δ * n ^ 3 := by rw [ht]; ring
    linarith
  have hSne : (S A x).Nonempty := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.1 hx
    exact ⟨a, Finset.mem_filter.2 ⟨ha, by simpa using hb⟩⟩
  have hs : (0 : ℝ) < (S A x).card := Nat.cast_pos.2 hSne.card_pos
  set T := S A x with hT
  set s : ℝ := (T.card : ℝ) with hsdef
  have hb0 : (0 : ℝ) ≤ (bad x).card := Nat.cast_nonneg _
  have hs1 : δ * n / 2 ≤ s := by
    refine le_of_mul_le_mul_right ?_ hs
    nlinarith
  have hs2 : ((bad x).card : ℝ) ≤ s ^ 2 / 8 := by
    have : 0 ≤ δ * n / 2 * s := by positivity
    linarith
  let F : ℤ → Finset ℤ := fun a => T.filter fun b => ((P A (a - b)).card : ℝ) < t
  let B := T.filter fun a => ((F a).card : ℝ) ≤ s / 4
  have hBT : B ⊆ T := Finset.filter_subset _ _
  have hcomp : ((T.filter fun a => ¬ ((F a).card : ℝ) ≤ s / 4).card : ℝ) ≤ s / 2 := by
    set R := T.filter fun a => ¬ ((F a).card : ℝ) ≤ s / 4 with hR
    have : (R.sigma F).card ≤ (bad x).card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) ?_ ?_
      · rintro ⟨a, b⟩ hp
        have hp := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
        have h1 := (Finset.mem_filter.1 hp.1).1
        have h2 := Finset.mem_filter.1 hp.2
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2.1⟩, h2.2⟩)
      · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    have h5 : (R.card : ℝ) * (s / 4) ≤ (bad x).card := by
      refine le_trans ?_ (Nat.cast_le.2 this)
      rw [Finset.card_sigma, Nat.cast_sum, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun a ha => ?_
      exact (not_le.1 (Finset.mem_filter.1 ha).2).le
    refine le_of_mul_le_mul_right ?_ (show 0 < s / 4 by positivity)
    nlinarith
  have hBc : s / 2 ≤ B.card := by
    have : (B.card : ℝ) + ((T.filter fun a => ¬ ((F a).card : ℝ) ≤ s / 4).card : ℝ) = s := by
      rw [hsdef]
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := T)
        (fun a => ((F a).card : ℝ) ≤ s / 4)
    linarith
  have hBpos : (0 : ℝ) < B.card := by linarith
  have hD : ∀ d ∈ B - B, s / 2 * t ^ 2 ≤ (N A d).card := by
    intro d hd
    obtain ⟨a, ha, a', ha', rfl⟩ := Finset.mem_sub.1 hd
    let G := T \ (F a ∪ F a')
    have hG : s / 2 ≤ G.card := by
      have g1 : (T.card : ℝ) ≤ G.card + (F a ∪ F a').card := by
        have := Finset.le_card_sdiff (F a ∪ F a') T
        have h' : T.card ≤ G.card + (F a ∪ F a').card := by
          simp only [G]; omega
        exact_mod_cast h'
      have g2 : ((F a ∪ F a').card : ℝ) ≤ (F a).card + (F a').card := by
        exact_mod_cast Finset.card_union_le _ _
      have g3 := (Finset.mem_filter.1 ha).2
      have g4 := (Finset.mem_filter.1 ha').2
      linarith
    have key := N_lower A G a a' t ht0.le ?_ ?_
    · exact (mul_le_mul_of_nonneg_right hG (sq_nonneg t)).trans key
    · intro b hb
      have hb := Finset.mem_sdiff.1 hb
      by_contra hc
      exact hb.2 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hb.1, not_le.1 hc⟩))
    · intro b hb
      have hb := Finset.mem_sdiff.1 hb
      by_contra hc
      exact hb.2 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hb.1, not_le.1 hc⟩))
  have hfin : ((B - B).card : ℝ) * (s / 2 * t ^ 2) ≤ n ^ 4 := by
    refine le_trans ?_ (N_sum A (B - B))
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hD
  refine ⟨B, hBT.trans (Finset.filter_subset _ _), Finset.card_pos.1 (Nat.cast_pos.1 hBpos),
    by linarith, ?_⟩
  refine le_of_mul_le_mul_right (hfin.trans ?_) (show 0 < s / 2 * t ^ 2 by positivity)
  have e1 : δ * n / 4 ≤ B.card := by linarith
  have e2 : δ * n / 4 ≤ s / 2 := by linarith
  calc n ^ 4 = 4096 / δ ^ 4 * (δ * n / 4) * ((δ * n / 4) * t ^ 2) := by
        rw [ht]; field_simp; norm_num
    _ ≤ _ := by gcongr

lemma bsg_add (A : Finset ℤ) (δ : ℝ) (hδ : 0 < δ) (hA : A.Nonempty)
    (h : δ * (A.card : ℝ) ^ 3 ≤ Finset.addEnergy A A) :
    ∃ B ⊆ A, δ * A.card / 4 ≤ B.card ∧
      ((B + B).card : ℝ) ≤ 2 ^ 24 / δ ^ 8 * B.card := by
  obtain ⟨B, hBA, hB, h1, h2⟩ := bsg A δ hδ hA h
  refine ⟨B, hBA, h1, ?_⟩
  have hb : (0 : ℝ) < B.card := Nat.cast_pos.2 hB.card_pos
  have h3 := Finset.pluennecke_ruzsa_inequality_nsmul_sub hB B 2
  rw [two_nsmul] at h3
  have h4 : ((B + B).card : ℝ) ≤ (((B - B).card : ℝ) / B.card) ^ 2 * B.card := by
    have h3' := (NNRat.cast_le (K := ℝ)).2 h3
    push_cast at h3'
    exact h3'
  refine h4.trans ?_
  have h5 : ((B - B).card : ℝ) / B.card ≤ 4096 / δ ^ 4 := (div_le_iff₀ hb).2 h2
  calc _ ≤ (4096 / δ ^ 4) ^ 2 * (B.card : ℝ) := by gcongr
    _ = _ := by rw [div_pow]; ring

lemma nat_bsg (A : Finset ℕ) (δ : ℝ) (hδ : 0 < δ) (hA : A.Nonempty)
    (h : δ * (A.card : ℝ) ^ 3 ≤ Finset.addEnergy A A) :
    ∃ B ⊆ A, δ * A.card / 4 ≤ B.card ∧
      ((B + B).card : ℝ) ≤ 2 ^ 24 / δ ^ 8 * B.card := by
  classical
  have hinj : Function.Injective (Nat.castAddMonoidHom ℤ) := Nat.cast_injective
  have hc : ∀ X : Finset ℕ, (X.image (Nat.castAddMonoidHom ℤ)).card = X.card := fun X =>
    Finset.card_image_of_injective _ hinj
  have hE : Finset.addEnergy A A ≤ Finset.addEnergy (A.image (Nat.castAddMonoidHom ℤ))
      (A.image (Nat.castAddMonoidHom ℤ)) := by
    unfold Finset.addEnergy
    refine Finset.card_le_card_of_injOn
      (fun p => (((p.1.1 : ℤ), (p.1.2 : ℤ)), ((p.2.1 : ℤ), (p.2.2 : ℤ)))) ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq]
      refine ⟨⟨⟨Finset.mem_image_of_mem _ hp.1.1.1, Finset.mem_image_of_mem _ hp.1.1.2⟩,
        Finset.mem_image_of_mem _ hp.1.2.1, Finset.mem_image_of_mem _ hp.1.2.2⟩, ?_⟩
      exact_mod_cast hp.2
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
  obtain ⟨B', hB', h1, h2⟩ := bsg_add (A.image (Nat.castAddMonoidHom ℤ)) δ hδ (hA.image _) (by
    rw [hc]; exact h.trans (Nat.cast_le.2 hE))
  obtain ⟨B, hBA, rfl⟩ := Finset.subset_image_iff.1 hB'
  refine ⟨B, by exact_mod_cast hBA, ?_, ?_⟩
  · simpa only [hc] using h1
  · rw [← Finset.image_add] at h2
    simpa only [hc] using h2

lemma energy_cube (A : Finset ℕ) : (Finset.addEnergy A A : ℝ) ≤ (A.card : ℝ) ^ 3 := by
  have : Finset.addEnergy A A ≤ (A ×ˢ (A ×ˢ A)).card := by
    unfold Finset.addEnergy
    refine Finset.card_le_card_of_injOn (fun p => (p.1.1, (p.1.2, p.2.1))) ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp
      simp only [Finset.mem_coe, Finset.mem_product]
      tauto
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hp' h
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp hp'
      simp only [Prod.mk.injEq] at h ⊢
      omega
  refine (Nat.cast_le.2 this).trans (le_of_eq ?_)
  simp only [Finset.card_product]
  push_cast; ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1.H1 := by
  intro M
  refine ⟨256 + 48 * M, by positivity, fun A hA => ?_⟩
  set C : ℝ := 256 + 48 * (M : ℝ) with hC
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hC256 : 256 ≤ C := by linarith
  have hne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hA
  have hn1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hne.card_pos
  set n : ℝ := (A.card : ℝ) with hn
  set L := Real.log n with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hn1
  have hn3 : 0 < n ^ 3 := by positivity
  have hCL : C < L ^ 3 := by
    have h1 : C * n ^ 3 < n ^ 3 * L ^ 3 :=
      hA.trans_le (mul_le_mul_of_nonneg_right (energy_cube A) (by positivity))
    refine lt_of_mul_lt_mul_right ?_ hn3.le
    linarith
  have hL1 : 1 ≤ L := by
    by_contra hc
    have : L ^ 3 ≤ 1 := pow_le_one₀ hL0 (not_le.1 hc).le
    linarith
  have hLp : 0 < L := by linarith
  have hCp : 0 < C := by linarith
  obtain ⟨B, hBA, h1, h2⟩ := nat_bsg A (C / L ^ 3) (by positivity) hne (by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact hA.le)
  have hexp : Real.exp (L / 2) * Real.exp (L / 2) = n := by
    rw [← Real.exp_add, add_halves, hL, Real.exp_log (by linarith)]
  have hexp3 : L ^ 3 / 48 ≤ Real.exp (L / 2) := by
    have := Real.pow_div_factorial_le_exp (L / 2) (by positivity) 3
    norm_num [Nat.factorial] at this
    linarith
  have hBe : Real.exp (L / 2) ≤ B.card := by
    refine le_trans ?_ h1
    rw [← hn, ← hexp]
    have hL3 : 0 < L ^ 3 := by positivity
    have : 1 ≤ C / L ^ 3 * Real.exp (L / 2) / 4 := by
      calc (1 : ℝ) ≤ C / 192 := by linarith
        _ = C / L ^ 3 * (L ^ 3 / 48) / 4 := by field_simp; norm_num
        _ ≤ _ := by gcongr
    nlinarith [Real.exp_pos (L / 2)]
  have hBpos : (0 : ℝ) < B.card := (Real.exp_pos _).trans_le hBe
  have hlog : L / 2 ≤ Real.log B.card := (Real.le_log_iff_exp_le hBpos).2 hBe
  refine ⟨B, hBA, ?_, ?_⟩
  · have : (M : ℝ) ≤ B.card := by linarith
    exact_mod_cast this
  · refine h2.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hBpos.le
    calc (2 : ℝ) ^ 24 / (C / L ^ 3) ^ 8 = 2 ^ 24 * L ^ 24 / C ^ 8 := by
          rw [div_pow, ← pow_mul]; field_simp
      _ ≤ 2 ^ 24 * L ^ 40 / 256 ^ 8 := by
          have hp : L ^ 24 ≤ L ^ 40 := pow_le_pow_right₀ hL1 (by norm_num)
          gcongr
      _ = (L / 2) ^ 40 := by rw [div_pow]; ring
      _ ≤ _ := by gcongr
