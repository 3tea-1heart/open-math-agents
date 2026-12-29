import OMAStatements.S_mo_259902

open Polynomial UniqueFactorizationMonoid OMA.S_mo_259902

private theorem nodes {x : ℕ → ℤ} (hx : Function.Injective x) (d : ℕ) :
    Set.InjOn (fun i : Fin d => (x i : ℚ)) (↑(Finset.univ : Finset (Fin d))) := by
  intro i _ j _ h
  exact Fin.ext (hx (Int.cast_inj.mp h))

private theorem reconstruct_spec {x : ℕ → ℤ} (hx : Function.Injective x)
    {d : ℕ} (y : Fin d → ℤ) :
    (reconstruct x d y).Monic ∧ (reconstruct x d y).natDegree = d := by
  have h := Lagrange.degree_interpolate_lt
    (fun i : Fin d => (y i : ℚ) - (x i : ℚ) ^ d) (nodes hx d)
  rw [Finset.card_univ, Fintype.card_fin, ← degree_X_pow (R := ℚ)] at h
  exact ⟨(monic_X_pow d).add_of_left h,
    (natDegree_add_eq_left_of_degree_lt h).trans (natDegree_X_pow d)⟩

private theorem reconstruct_injective {x : ℕ → ℤ} (hx : Function.Injective x) (d : ℕ) :
    Function.Injective (reconstruct x d) := by
  intro a b hab
  unfold reconstruct at hab
  have he := add_left_cancel hab
  funext i
  have hi := Lagrange.values_eq_on_of_interpolate_eq _ _ (nodes hx d) he i (Finset.mem_univ i)
  exact Int.cast_inj.mp (sub_left_inj.mp hi)

private theorem candidate_spec {f : ℤ[X]} {x : ℕ → ℤ} {D : Finset ℕ}
    (hx : Function.Injective x) {g : ℚ[X]} (hg : g ∈ candidates f x D) :
    g.Monic ∧ g.natDegree ∈ D := by
  obtain ⟨d, hd, h⟩ := Finset.mem_biUnion.mp hg
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hm, he⟩ := reconstruct_spec hx y
  exact ⟨hm, he.symm ▸ hd⟩

private theorem candidate_count (f : ℤ[X]) {x : ℕ → ℤ}
    (hx : Function.Injective x) (D : Finset ℕ) :
    (candidates f x D).card = ∑ d ∈ D, ∏ i : Fin d, (f.eval (x i)).divisors.card := by
  unfold candidates
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_image_of_injective _ (reconstruct_injective hx d), Fintype.card_piFinset]
  · intro d _ e _ hne
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hg
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hg'
    apply hne
    calc
      d = (reconstruct x d a).natDegree := (reconstruct_spec hx a).2.symm
      _ = (reconstruct x e b).natDegree := by rw [ha, hb]
      _ = e := (reconstruct_spec hx b).2

private theorem candidate_reduction {f : ℤ[X]} {x : ℕ → ℤ} {D : Finset ℕ}
    (hx : Function.Injective x) (hn : ∀ i < f.natDegree, f.eval (x i) ≠ 0)
    (hD : D ⊂ Finset.Icc 1 f.natDegree) :
    (candidates f x D).card < (candidates f x (Finset.Icc 1 f.natDegree)).card := by
  obtain ⟨d, hd, hmiss⟩ := (Finset.ssubset_iff_of_subset hD.1).mp hD
  have hs : candidates f x D ⊆ candidates f x (Finset.Icc 1 f.natDegree) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ hD.1
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset hs).mpr ⟨reconstruct x d (fun _ => 1), ?_, ?_⟩
  · refine Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image.mpr ⟨fun _ => 1, ?_, rfl⟩⟩
    exact Fintype.mem_piFinset.mpr fun i =>
      Int.one_mem_divisors.mpr (hn i (lt_of_lt_of_le i.isLt (Finset.mem_Icc.mp hd).2))
  · intro hg
    have h := (candidate_spec hx hg).2
    rw [(reconstruct_spec hx _).2] at h
    exact hmiss h

private theorem candidate_of_dvd {f : ℤ[X]} {x : ℕ → ℤ} {D : Finset ℕ}
    (hf : f.Monic) (hx : Function.Injective x)
    (hn : ∀ i < f.natDegree, f.eval (x i) ≠ 0) (hD : D ⊆ Finset.Icc 1 f.natDegree)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree ∈ D)
    (hdvd : g ∣ f.map (algebraMap ℤ ℚ)) : g ∈ candidates f x D := by
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf hdvd
  rw [hg.leadingCoeff, C_1, mul_one] at hp
  have hpm : p.Monic := monic_of_injective (IsFractionRing.injective ℤ ℚ) (hp.symm ▸ hg)
  have hpf : p ∣ f := hf.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) hpm (by rwa [hp])
  let d := g.natDegree
  let y : Fin d → ℤ := fun i => p.eval (x i)
  refine Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image.mpr ⟨y, ?_, ?_⟩⟩
  · refine Fintype.mem_piFinset.mpr fun i => Int.mem_divisors.mpr ⟨eval_dvd hpf, ?_⟩
    exact hn i (lt_of_lt_of_le i.isLt (Finset.mem_Icc.mp (hD hd)).2)
  · have he : g.degree = (X ^ d : ℚ[X]).degree := by
      rw [degree_X_pow, degree_eq_natDegree hg.ne_zero]
    have hlt := degree_sub_lt_right he (monic_X_pow d).ne_zero
      (hg.leadingCoeff.trans (monic_X_pow d).leadingCoeff.symm)
    rw [degree_X_pow] at hlt
    unfold reconstruct
    rw [add_comm]
    symm
    apply sub_eq_iff_eq_add.mp
    refine Lagrange.eq_interpolate_of_eval_eq _ (nodes hx d) ?_ ?_
    · rwa [Finset.card_univ, Fintype.card_fin]
    · intro i _
      rw [eval_sub, eval_pow, eval_X]
      congr 1
      exact (congrArg (eval (x i : ℚ)) hp.symm).trans
        (eval_map_apply (p := p) (algebraMap ℤ ℚ) (x i))

private theorem sift_correct {F : ℚ[X]} (hF : F ≠ 0) (hsq : Squarefree F)
    {S : Finset ℚ[X]} (hs : ∀ g ∈ S, g.Monic ∧ ¬ IsUnit g)
    (hcover : ∀ g : ℚ[X], g.Monic → Irreducible g → g ∣ F → g ∈ S) :
    (sift F S).val = normalizedFactors F := by
  apply (Multiset.Nodup.ext (sift F S).nodup
    ((squarefree_iff_nodup_normalizedFactors hF).mp hsq)).mpr
  intro g
  rw [Finset.mem_val, sift, Finset.mem_filter, Polynomial.mem_normalizedFactors_iff hF]
  constructor
  · rintro ⟨hg, hrem, hmin⟩
    have hdvd := EuclideanDomain.mod_eq_zero.mp hrem
    obtain ⟨hm, hnu⟩ := hs g hg
    obtain ⟨p, hp⟩ := exists_mem_normalizedFactors hm.ne_zero hnu
    obtain ⟨hirr, hpm, hpg⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hp
    have he := hmin p (hcover p hpm hirr (hpg.trans hdvd)) (EuclideanDomain.mod_eq_zero.mpr hpg)
    exact ⟨he ▸ hirr, hm, hdvd⟩
  · rintro ⟨hirr, hm, hdvd⟩
    refine ⟨hcover g hm hirr hdvd, EuclideanDomain.mod_eq_zero.mpr hdvd, ?_⟩
    intro p hp hrem
    obtain ⟨hpm, hnu⟩ := hs p hp
    have ha := (hirr.dvd_iff.mp (EuclideanDomain.mod_eq_zero.mp hrem)).resolve_left hnu
    have he := normalize_eq_normalize_iff_associated.mpr ha.symm
    rwa [hpm.normalize_eq_self, hm.normalize_eq_self] at he

theorem OMA.solution : type_of% @OMA.S_mo_259902.main := by
  intro f x D F hf hsq hx hn hD hdeg
  refine ⟨candidate_count f hx D, candidate_reduction hx hn, ?_⟩
  apply sift_correct (hf.map (algebraMap ℤ ℚ)).ne_zero hsq
  · intro g hg
    obtain ⟨hm, hd⟩ := candidate_spec hx hg
    exact ⟨hm, not_isUnit_of_natDegree_pos g (Finset.mem_Icc.mp (hD hd)).1⟩
  · intro g hm hi hdvd
    exact candidate_of_dvd hf hx hn hD hm (hdeg g hm hi hdvd) hdvd
