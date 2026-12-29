import OMAReductions.R_Erdos91_erdos_91_R3_H2_R1
-- Step Erdos91.erdos_91.R3.H2.R1.H1
-- Credit: @amp2600

/-!
Remove one endpoint of each pair at the rare distance. A strict jump forces
every such deletion to cost exactly one point per pair. Under uniqueness all
remaining sets have equal energy. Vary the deletion choices on two pairs:
the mixed difference of the four energies forces perpendicularity.
-/

open Finset EuclideanGeometry Filter Erdos91
open scoped Classical
namespace RareJump

private noncomputable def energy (A : Finset ℝ²) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos91.erdos_91.R3.lean
-- Credit: @chenran818 for the R3 energy lemmas (via LTS Wiki).
-- The energy_erase and dist_sq_formula lemmas below are from R3. The
-- similarity argument adapts its energy_similar_diameter to equal spectra.
private theorem energy_erase (A : Finset ℝ²) (x : ℝ²) (hx : x∈A) :
    (∑ u ∈ A, ∑ v ∈ A, dist u v ^ 2) =
      (∑ u ∈ A.erase x, ∑ v ∈ A.erase x, dist u v ^ 2) +
        2 * ∑ v ∈ A, dist x v ^ 2 := by
  classical
  have h1 := Finset.sum_erase_add A (fun u => ∑ v ∈ A, dist u v ^ 2) hx
  have h2 : (∑ u ∈ A.erase x, ∑ v ∈ A, dist u v ^ 2) =
      (∑ u ∈ A.erase x, ∑ v ∈ A.erase x, dist u v ^ 2) +
        (∑ u ∈ A.erase x, dist u x^2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    exact (Finset.sum_erase_add A (fun v => dist u v ^ 2) hx).symm
  have h3 : (∑ u ∈ A.erase x, dist u x ^ 2) = ∑ v ∈ A, dist x v ^ 2 := by
    have hh := Finset.sum_erase_add A (fun u => dist u x ^ 2) hx
    simp at hh
    rw [hh]
    exact Finset.sum_congr rfl (fun u hu => by rw [dist_comm u x])
  rw [h2,h3] at h1
  linarith

private theorem dist_sq_formula (x y : ℝ²) :
    dist x y^2=(x 0-y 0)^2+(x 1-y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem pair_mem {A : Finset ℝ²} {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    dist x y ∈ distanceSet A :=
  mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,hne⟩,rfl⟩

private theorem energy_same {S T : Finset ℝ²} (hs : DilationEquivSimilar S T)
    (hd : distanceSet S = distanceSet T) : energy S = energy T := by
  obtain ⟨f,hf⟩ := hs
  have hi : S.image f = T := by
    apply Finset.coe_injective
    simpa [Finset.coe_image] using hf
  have iso (x : ℝ²) (hx : x ∈ S) (y : ℝ²) (hy : y ∈ S) : dist (f x) (f y) = dist x y := by
    by_cases h : x = y
    · simp [h]
    have hn : (distanceSet S).Nonempty := ⟨_, pair_mem hx hy h⟩
    have hm := max'_mem _ hn
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp hm
    obtain ⟨ha,hb,hnab⟩ := mem_offDiag.mp hab
    change dist a b = (distanceSet S).max' hn at he
    have hfmem (z) (hz : z ∈ S) : f z ∈ T := by
      rw [← hi]; exact mem_image.mpr ⟨z,hz,rfl⟩
    have hu := pair_mem (hfmem a ha) (hfmem b hb) (f.injective.ne hnab)
    rw [← hd] at hu
    have h1 : dist (f a) (f b) ≤ dist a b := (le_max' _ _ hu).trans_eq he.symm
    rw [Dilation.dist_eq] at h1
    have hm' : dist a b ∈ distanceSet T := by rw [← hd]; exact pair_mem ha hb hnab
    obtain ⟨⟨p,q⟩,hpq,he'⟩ := mem_image.mp hm'
    obtain ⟨hp,hq,hpq'⟩ := mem_offDiag.mp hpq
    change p ∈ T at hp
    change q ∈ T at hq
    rw [← hi] at hp hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    have h2 : dist u v ≤ dist a b := (le_max' _ _ (pair_mem hu hv (fun e => hpq' (congrArg f e)))).trans_eq he.symm
    have eq : dist (f u) (f v) = dist a b := he'
    rw [Dilation.dist_eq] at eq
    have pos : 0 < dist a b := dist_pos.mpr hnab
    have hp' : 0 < (Dilation.ratio f : ℝ) := by exact_mod_cast Dilation.ratio_pos f
    have hr : (Dilation.ratio f : ℝ) = 1 := by
      apply le_antisymm
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left h2 hp'.le]
    rw [Dilation.dist_eq,hr,one_mul]
  unfold energy
  rw [← hi,sum_image f.injective.injOn]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_image f.injective.injOn]
  exact sum_congr rfl fun y hy => by rw [iso x hx y hy]

private theorem two_deleted (A : Finset ℝ²) (x y : ℝ²) (hx : x ∈ A) (hy : y ∈ A.erase x) :
    energy ((A.erase x).erase y) =
      energy A - 2 * (∑ z ∈ A, dist x z ^ 2) - 2 * (∑ z ∈ A, dist y z ^ 2) +
        2 * dist x y ^ 2 := by
  unfold energy
  have h := sum_erase_add A (fun z => dist y z ^ 2) hx
  rw [dist_comm y x] at h
  linarith only [energy_erase A x hx,energy_erase (A.erase x) y hy,h]

private def orient (x y : ℝ²) : Prop := WellOrderingRel x y

private theorem oriented {x y : ℝ²} (h : x ≠ y) : orient x y ∨ orient y x := by
  let _ : LinearOrder ℝ² := linearOrderOfSTO WellOrderingRel
  exact (show x < y ∨ y < x from lt_or_gt_of_ne h)

private theorem not_both {x y : ℝ²} (h : orient x y) (h' : orient y x) : False := by
  let _ : LinearOrder ℝ² := linearOrderOfSTO WellOrderingRel
  exact lt_asymm (show x < y from h) h'

private theorem edge_family (B : Finset ℝ²) (d : ℝ) :
    ∃ E : Finset (ℝ² × ℝ²), E.card ≤ distanceMultiplicity B d ∧
      (∀ p ∈ E, p.1 ≠ p.2) ∧
      ∀ S : Finset ℝ², S ⊆ B → (∀ p ∈ E, p.1 ∉ S ∨ p.2 ∉ S) →
        distanceSet S ⊆ (distanceSet B).erase d := by
  let F := B.offDiag.filter fun p => dist p.1 p.2 = d
  let E := F.filter fun p => orient p.1 p.2
  have valid {p} (hp : p ∈ E) : p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 :=
    mem_offDiag.mp (mem_filter.mp (mem_filter.mp hp).1).1
  refine ⟨E, ?_, fun p hp => (valid hp).2.2, ?_⟩
  · have disj : Disjoint E (E.image Prod.swap) := by
      apply disjoint_left.mpr
      intro p hp h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact not_both (mem_filter.mp hq).2 (mem_filter.mp hp).2
    have sub : E ∪ E.image Prod.swap ⊆ F := by
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp h).1
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb,hn⟩ := valid hq
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,hn.symm⟩,
        (dist_comm q.2 q.1).trans (mem_filter.mp (mem_filter.mp hq).1).2⟩
    have hc := card_le_card sub
    rw [card_union_of_disjoint disj,card_image_of_injective _ (Function.LeftInverse.injective
      (show Function.LeftInverse Prod.swap (Prod.swap : ℝ² × ℝ² → ℝ² × ℝ²) from Prod.swap_swap))] at hc
    change E.card ≤ F.card / 2
    omega
  · intro S hS avoid t ht
    obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp he
    refine mem_erase.mpr ⟨?_,pair_mem (hS hx) (hS hy) hne⟩
    change dist x y ≠ d
    intro heq
    rcases oriented hne with h | h
    · have hw : (x,y) ∈ E := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hS hx,hS hy,hne⟩,heq⟩,h⟩
      exact (avoid _ hw).elim (fun e => e hx) (fun e => e hy)
    · have hw : (y,x) ∈ E := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hS hy,hS hx,hne.symm⟩,(dist_comm y x).trans heq⟩,h⟩
      exact (avoid _ hw).elim (fun e => e hy) (fun e => e hx)

private theorem cap {B : Finset ℝ²} {n : ℕ} {D : Finset ℝ}
    (jump : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n+1))
    (hD : D.card = minimalDistinctDistances ℝ² n)
    (hs : distanceSet B ⊆ D) : B.card ≤ n := by
  by_contra! h
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show n+1 ≤ B.card by omega)
  have sub : distanceSet A ⊆ D := by
    intro d hd
    obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hd
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp he
    exact hs (pair_mem (hA hx) (hA hy) hne)
  have lower : minimalDistinctDistances ℝ² (n+1) ≤ (distanceSet A).card :=
    Nat.sInf_le ⟨A,ha,rfl⟩
  exact (not_le.mpr jump) (lower.trans ((card_le_card sub).trans_eq hD))

private def perp (p q : ℝ² × ℝ²) : Prop :=
  (p.1 0 - p.2 0) * (q.1 0 - q.2 0) + (p.1 1 - p.2 1) * (q.1 1 - q.2 1) = 0

private theorem rectangle {A : Finset ℝ²} {n : ℕ} {D : Finset ℝ}
    (jump : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n+1))
    (hD : D.card = minimalDistinctDistances ℝ² n)
    (unique : UniqueMinimizer n) (large : n+2 ≤ A.card)
    (p q : ℝ² × ℝ²)
    (ok : ∀ x y, (x = p.1 ∨ x = p.2) → (y = q.1 ∨ y = q.2) →
      distanceSet ((A.erase x).erase y) ⊆ D) : perp p q := by
  let cost (x : ℝ²) := 2 * (∑ z ∈ A, dist x z ^ 2)
  let result (x y : ℝ²) := (A.erase x).erase y
  have spec (x y : ℝ²) (hx : x = p.1 ∨ x = p.2) (hy : y = q.1 ∨ y = q.2) :
      IsOptimal (result x y) n ∧ distanceSet (result x y) = D ∧
      energy (result x y) = energy A - cost x - cost y + 2 * dist x y ^ 2 := by
    have sub := ok x y hx hy
    have hc := cap jump hD sub
    have h1 : A.card - 1 ≤ (A.erase x).card := by
      by_cases h : x ∈ A
      · rw [card_erase_of_mem h]
      · rw [erase_eq_of_notMem h]; omega
    have h2 : y ∈ A.erase x := by
      by_contra h
      rw [erase_eq_of_notMem h] at hc
      omega
    rw [card_erase_of_mem h2] at hc
    have h3 : x ∈ A := by
      by_contra h
      rw [erase_eq_of_notMem h] at hc
      omega
    have hc' : (result x y).card = n := by
      unfold result
      rw [card_erase_of_mem h2]
      omega
    have he : distanceSet (result x y) = D := by
      apply eq_of_subset_of_card_le sub
      rw [hD]
      exact Nat.sInf_le ⟨result x y,hc',rfl⟩
    exact ⟨⟨hc',by unfold distinctDistances; rw [he,hD]⟩,he,two_deleted A x y h3 h2⟩
  obtain ⟨h0,d0,e0⟩ := spec p.1 q.1 (.inl rfl) (.inl rfl)
  obtain ⟨h1,d1,e1⟩ := spec p.1 q.2 (.inl rfl) (.inr rfl)
  obtain ⟨h2,d2,e2⟩ := spec p.2 q.1 (.inr rfl) (.inl rfl)
  obtain ⟨h3,d3,e3⟩ := spec p.2 q.2 (.inr rfl) (.inr rfl)
  have r1 := energy_same (unique _ _ h0 h1) (d0.trans d1.symm)
  have r2 := energy_same (unique _ _ h2 h3) (d2.trans d3.symm)
  rw [dist_sq_formula] at e0 e1 e2 e3
  unfold perp
  linarith only [e0,e1,e2,e3,r1,r2]

private theorem no_three (p q s : ℝ² × ℝ²) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hs : s.1 ≠ s.2)
    (hpq : perp p q) (hps : perp p s) (hqs : perp q s) : False := by
  have ne (a : ℝ² × ℝ²) (h : a.1 ≠ a.2) :
      (a.1 0 - a.2 0)^2 + (a.1 1 - a.2 1)^2 ≠ 0 := by
    rw [← dist_sq_formula]
    exact pow_ne_zero _ (dist_ne_zero.mpr h)
  apply mul_ne_zero (mul_ne_zero (ne p hp) (ne q hq)) (ne s hs)
  unfold perp at hpq hps hqs
  generalize p.1 0 - p.2 0 = a, p.1 1 - p.2 1 = b, q.1 0 - q.2 0 = c,
    q.1 1 - q.2 1 = d, s.1 0 - s.2 0 = e, s.1 1 - s.2 1 = f at *
  linear_combination
    ((a*c+b*d)*(e^2+f^2) - 2*(a*e+b*f)*(c*e+d*f))*hpq +
    (a*e+b*f)*(c^2+d^2)*hps + (c*e+d*f)*(a^2+b^2)*hqs

end RareJump

open RareJump

theorem OMA.solution : OMA.R_Erdos91_erdos_91_R3_H2_R1.H1 := by
  rintro n r hr jump ⟨B,hB,hc,d,hd,hrare⟩ unique
  let D := (distanceSet B).erase d
  have hD : D.card = minimalDistinctDistances ℝ² n := by
    unfold distinctDistances at hc
    unfold D
    rw [card_erase_of_mem hd,hc]
    omega
  obtain ⟨E,he,ne,avoid⟩ := edge_family B d
  have er := he.trans hrare
  have many : r ≤ E.card := by
    let S := B \ (E.image Prod.fst)
    have sub : distanceSet S ⊆ D := avoid S sdiff_subset
      (fun e he => Or.inl fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨e,he,rfl⟩))
    have h := cap jump hD sub
    have lo := le_card_sdiff (E.image Prod.fst) B
    have lim : (E.image Prod.fst).card ≤ E.card := card_image_le
    unfold S at h
    omega
  have orth (p q : ℝ² × ℝ²) (hp : p ∈ E) (hq : q ∈ E) (hpq : p ≠ q) : perp p q := by
    let R := (E.erase p).erase q
    let A := B \ (R.image Prod.fst)
    have cardR : R.card = E.card - 1 - 1 := by
      unfold R
      rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm,hq⟩),card_erase_of_mem hp]
    have large : n+2 ≤ A.card := by
      have lo := le_card_sdiff (R.image Prod.fst) B
      have lim : (R.image Prod.fst).card ≤ R.card := card_image_le
      unfold A
      omega
    apply rectangle jump hD unique large p q
    intro x y hx hy
    apply avoid
    · exact (erase_subset _ _).trans ((erase_subset _ _).trans sdiff_subset)
    intro e he
    by_cases h : e = p
    · subst e
      rcases hx with rfl | rfl
      · exact Or.inl fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
      · exact Or.inr fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
    by_cases h' : e = q
    · subst e
      rcases hy with rfl | rfl
      · exact Or.inl fun h => (mem_erase.mp h).1 rfl
      · exact Or.inr fun h => (mem_erase.mp h).1 rfl
    have her : e ∈ R := mem_erase.mpr ⟨h',mem_erase.mpr ⟨h,he⟩⟩
    left
    intro hx'
    have hin : e.1 ∈ A := (mem_erase.mp (mem_erase.mp hx').2).2
    exact (mem_sdiff.mp hin).2 (mem_image.mpr ⟨e,her,rfl⟩)
  obtain ⟨p,hp,q,hq,s,hs,hpq,hps,hqs⟩ := two_lt_card.mp (show 2 < E.card by omega)
  exact no_three p q s (ne p hp) (ne q hq) (ne s hs) (orth p q hp hq hpq)
    (orth p s hp hs hps) (orth q s hq hs hqs)
