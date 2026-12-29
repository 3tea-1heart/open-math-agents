import OMAStatements.S_mo_140854_c2

namespace OMA.P_mo_140854_c2
open Filter

/-- One step down in the chain of primes. -/
lemma step {A : Type*} [CommRing A] [IsDomain A] (y z : A) 
    (hy : y ≠ 0) (h : ∀ n : ℕ, y ^ n ∣ z) (Q : Ideal A) [hQ : Q.IsPrime] (hyQ : y ∈ Q) :
    ∃ Q' : Ideal A, Q'.IsPrime ∧ z ∈ Q' ∧ Q' < Q := by
  let S : Submonoid A := Q.primeCompl ⊔ Submonoid.powers y
  have hd : Disjoint ((Ideal.span {z} : Ideal A) : Set A) (S : Set A) := by
    rw [Set.disjoint_left]
    intro a ha haS
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨s, hs, t, ⟨n, rfl⟩, hst⟩ := Submonoid.mem_sup.1 haS
    obtain ⟨d, hd⟩ := h (n + 1)
    apply hs
    have : s = c * d * y := by
      apply mul_right_cancel₀ (pow_ne_zero n hy)
      simp only at hst
      rw [hst, hd]; ring
    rw [this]
    exact Q.mul_mem_left _ hyQ
  obtain ⟨Q', hp, hle, hdis⟩ := Ideal.exists_le_prime_disjoint _ S hd
  have hzQ : z ∈ Q' := hle (Ideal.mem_span_singleton_self z)
  have hyn : y ∉ Q' := fun hh => Set.disjoint_left.1 hdis hh
    ((le_sup_right : Submonoid.powers y ≤ S) (Submonoid.mem_powers y))
  refine ⟨Q', hp, hzQ, lt_of_le_of_ne ?_ ?_⟩
  · intro a ha
    by_contra hna
    exact Set.disjoint_left.1 hdis ha ((le_sup_left : Q.primeCompl ≤ S) hna)
  · rintro rfl; exact hyn hyQ

lemma dim_top {A : Type*} [CommRing A] [IsDomain A] (y : ℕ → A) (h0 : ¬ IsUnit (y 0))
    (hne : ∀ k, y k ≠ 0) (h : ∀ k n, y k ^ n ∣ y (k + 1)) : ringKrullDim A = ⊤ := by
  obtain ⟨M, hM, hyM⟩ := exists_max_ideal_of_mem_nonunits h0
  let T : ℕ → Type _ := fun k => {Q : PrimeSpectrum A // y k ∈ Q.asIdeal}
  have hst : ∀ k (Q : T k), ∃ Q' : T (k + 1), Q'.1 < Q.1 := by
    rintro k ⟨Q, hQ⟩
    have := Q.2
    obtain ⟨Q', hp, hz, hlt⟩ := step (y k) (y (k + 1)) (hne _) (h k) Q.asIdeal hQ
    exact ⟨⟨⟨Q', hp⟩, hz⟩, hlt⟩
  choose nx hnx using hst
  let q : ∀ k, T k := fun k => Nat.rec ⟨⟨M, hM.isPrime⟩, hyM⟩ (fun k Q => nx k Q) k
  have hanti : StrictAnti (fun k => (q k).1) := strictAnti_nat_of_succ_lt fun k => hnx k (q k)
  rw [ringKrullDim, Order.krullDim_eq_top_iff]
  have : InfiniteDimensionalOrder (PrimeSpectrum A) := by
    refine ⟨fun n => ⟨⟨n, fun i => (q (n - i)).1, ?_⟩, rfl⟩⟩
    intro i
    apply hanti
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  infer_instance

/-- A function tending to infinity along an ultrafilter that is not countably complete. -/
lemma exists_unbounded {X : Type*} (F : Ultrafilter X)
    (hF : ¬ CountableInterFilter (F : Filter X)) :
    ∃ h : X → ℕ, ∀ m, ∀ᶠ i in (F : Filter X), m ≤ h i := by
  have : ∃ A : ℕ → Set X, (∀ k, A k ∈ (F : Filter X)) ∧ (⋂ k, A k) ∉ (F : Filter X) := by
    by_contra hcon
    push Not at hcon
    apply hF
    refine ⟨fun S hS hmem => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
      rw [Set.sInter_range]
      exact hcon f fun k => hmem _ ⟨k, rfl⟩
  obtain ⟨A, hA, hI⟩ := this
  have hc : (⋂ k, A k)ᶜ ∈ (F : Filter X) := Ultrafilter.compl_mem_iff_notMem.2 hI
  classical
  have hex : ∀ i : X, ∃ k, i ∈ (⋂ k, A k)ᶜ → i ∉ A k := by
    intro i
    by_cases hi : i ∈ ⋂ k, A k
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨k, hk⟩ := not_forall.1 (fun h => hi (Set.mem_iInter.2 h))
      exact ⟨k, fun _ => hk⟩
  choose h hh using hex
  refine ⟨h, fun m => ?_⟩
  have h1 : ∀ᶠ i in (F : Filter X), ∀ j ∈ Finset.range m, i ∈ A j :=
    (Filter.eventually_all_finset _).2 fun j _ => hA j
  filter_upwards [h1, hc] with i hi hci
  by_contra hlt
  exact hh i hci (hi (h i) (Finset.mem_range.2 (not_le.1 hlt)))

lemma main_top {X : Type*} (F : Ultrafilter X) (hF : ¬ CountableInterFilter (F : Filter X))
    (R : Type*) [CommRing R] (H : ∀ n : ℕ, ∃ x : R, ¬ x ^ (n + 1) ∣ x ^ n) :
    ringKrullDim (Germ (F : Filter X) R) = ⊤ := by
  obtain ⟨h, hh⟩ := exists_unbounded F hF
  choose x hx using H
  let u : X → R := fun i => x (h i ^ h i)
  let y : ℕ → Germ (F : Filter X) R := fun k => ((fun i => u i ^ (h i ^ k) : X → R) : Germ _ R)
  have hy0 : y 0 = ((u : X → R) : Germ (F : Filter X) R) := by simp [y]
  have hdiv : ∀ k n, y k ^ n ∣ y (k + 1) := by
    intro k n
    refine ⟨((fun i => u i ^ (h i ^ (k + 1) - h i ^ k * n) : X → R) : Germ _ R), ?_⟩
    simp only [y]
    rw [← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hh n] with i hi
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (by rw [pow_succ]; gcongr)]
  -- the key non-vanishing
  have key : ∀ k n (c : Germ (F : Filter X) R), y k ^ n * (1 - c * y 0) ≠ 0 := by
    intro k n c
    induction c using Germ.inductionOn with | _ c => ?_
    intro h0
    rw [hy0] at h0
    simp only [y] at h0
    have h0' : (((fun i => u i ^ (h i ^ k)) ^ n * (1 - c * u) : X → R) : Germ (F : Filter X) R)
        = ((0 : X → R) : Germ (F : Filter X) R) := h0
    rw [Germ.coe_eq] at h0'
    obtain ⟨i, hi, hn, hk⟩ := (h0'.and ((hh (n + 1)).and (hh (k + 1)))).exists
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at hi
    rw [← pow_mul] at hi
    have hle : h i ^ k * n ≤ h i ^ h i := by
      calc h i ^ k * n ≤ h i ^ k * h i := by gcongr; omega
        _ = h i ^ (k + 1) := (pow_succ _ _).symm
        _ ≤ h i ^ h i := Nat.pow_le_pow_right (by omega) hk
    apply hx (h i ^ h i)
    change u i ^ (h i ^ h i + 1) ∣ u i ^ (h i ^ h i)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    refine ⟨c i, ?_⟩
    rw [hd]
    linear_combination (u i ^ d) * hi
  have hmono : ∀ k k', k ≤ k' → y k ∣ y k' := by
    intro k k' hkk
    induction hkk with
    | refl => exact dvd_rfl
    | step _ ih => exact ih.trans (by simpa using hdiv _ 1)
  let S : Submonoid (Germ (F : Filter X) R) :=
    { carrier := {z | ∃ k c, z ∣ y k * (1 - c * y 0)}
      one_mem' := ⟨0, 0, one_dvd _⟩
      mul_mem' := by
        rintro a b ⟨k, c, hc⟩ ⟨k', c', hc'⟩
        refine ⟨max k k' + 1, c + c' - c * c' * y 0, (mul_dvd_mul hc hc').trans ?_⟩
        have h1 : y k * y k' ∣ y (max k k' + 1) :=
          (mul_dvd_mul (hmono _ _ (le_max_left k k')) (hmono _ _ (le_max_right k k'))).trans
            (by simpa [sq] using hdiv (max k k') 2)
        have h2 := mul_dvd_mul_right h1 ((1 - c * y 0) * (1 - c' * y 0))
        convert h2 using 1 <;> ring }
  have hd : Disjoint ((⊥ : Ideal (Germ (F : Filter X) R)) : Set (Germ (F : Filter X) R))
      (S : Set (Germ (F : Filter X) R)) := by
    rw [Set.disjoint_left]
    rintro a ha ⟨k, c, hc⟩
    have ha0 : a = 0 := by simpa using ha
    rw [ha0, zero_dvd_iff] at hc
    exact key k 1 c (by simpa using hc)
  obtain ⟨P, hP, -, hdis⟩ := Ideal.exists_le_prime_disjoint _ S hd
  have hnot : ∀ k c, y k * (1 - c * y 0) ∉ P := fun k c hh =>
    Set.disjoint_left.1 hdis hh ⟨k, c, dvd_rfl⟩
  have hq : ringKrullDim (Germ (F : Filter X) R ⧸ P) = ⊤ := by
    apply dim_top (fun k => Ideal.Quotient.mk P (y k))
    · intro hu
      obtain ⟨c, hc⟩ := hu.exists_left_inv
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      apply hnot 0 c
      apply P.mul_mem_left
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc, map_one, sub_self]
    · intro k hk
      exact hnot k 0 (P.mul_mem_right _ (Ideal.Quotient.eq_zero_iff_mem.1 hk))
    · intro k n
      rw [← map_pow]
      exact map_dvd _ (hdiv k n)
  exact top_le_iff.1 (hq ▸ ringKrullDim_quotient_le P)

lemma not_top {A : Type*} [CommRing A] (n : ℕ) (h : ∀ x : A, x ^ (n + 1) ∣ x ^ n) :
    ringKrullDim A ≠ ⊤ := by
  have h0 : Ring.KrullDimLE 0 A := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    rw [Ideal.isMaximal_iff]
    refine ⟨(Ideal.ne_top_iff_one I).1 hI.ne_top, fun J x hIJ hxI hxJ => ?_⟩
    obtain ⟨c, hc⟩ := h x
    have h1 : x ^ n * (1 - x * c) ∈ I := by
      have : x ^ n * (1 - x * c) = 0 := by linear_combination hc
      rw [this]; exact I.zero_mem
    have h2 := (hI.mem_or_mem h1).resolve_left fun hh => hxI (hI.mem_of_pow_mem _ hh)
    have := J.add_mem (hIJ h2) (J.mul_mem_right c hxJ)
    simpa using this
  have h1 : ringKrullDim A ≤ (0 : ℕ) := Order.krullDimLE_iff 0 (PrimeSpectrum A) |>.1 h0
  intro ht
  rw [ht] at h1
  exact absurd h1 (by decide)

lemma of_one_le {R : Type*} [CommRing R] (h : 1 ≤ ringKrullDim R) (n : ℕ) :
    ∃ x : R, ¬ x ^ (n + 1) ∣ x ^ n := by
  by_contra hcon
  push Not at hcon
  rw [ringKrullDim, show (1 : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) from rfl,
    Order.le_krullDim_iff] at h
  obtain ⟨l, hl⟩ := h
  have hlt : l ⟨0, by omega⟩ < l ⟨1, by omega⟩ := l.strictMono (by simp [Fin.lt_def])
  obtain ⟨x, hx1, hx0⟩ := Set.exists_of_ssubset
    (show ((l ⟨0, by omega⟩).asIdeal : Set R) ⊂ (l ⟨1, by omega⟩).asIdeal from hlt)
  obtain ⟨c, hc⟩ := hcon x
  have hp := (l ⟨0, by omega⟩).2
  have h1 : x ^ n * (1 - x * c) ∈ (l ⟨0, by omega⟩).asIdeal := by
    have : x ^ n * (1 - x * c) = 0 := by linear_combination hc
    rw [this]; exact Ideal.zero_mem _
  have h2 := (hp.mem_or_mem h1).resolve_left fun hh => hx0 (hp.mem_of_pow_mem _ hh)
  have h3 := (l ⟨1, by omega⟩).asIdeal.add_mem (hlt.le h2) (Ideal.mul_mem_right c _ hx1)
  exact (l ⟨1, by omega⟩).2.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h3))

end OMA.P_mo_140854_c2

open OMA.P_mo_140854_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_140854_c2.main := by
  intro X F hF R _
  refine ⟨fun h => main_top F hF R (of_one_le h), fun ht => ?_, fun H => ?_⟩
  · rintro ⟨n, hn⟩
    refine not_top n (fun x => ?_) ht
    induction x using Germ.inductionOn with | _ x => ?_
    choose c hc using hn
    refine ⟨((fun i => c (x i) : X → R) : Germ (F : Filter X) R), ?_⟩
    rw [← Germ.coe_pow, ← Germ.coe_pow, ← Germ.coe_mul]
    congr 1
    funext i
    exact hc (x i)
  · push Not at H
    exact main_top F hF R H
