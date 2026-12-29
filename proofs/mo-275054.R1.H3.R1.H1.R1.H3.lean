import OMAReductions.R_mo_275054_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Linear bound for the prime support of a prime-minimal finite solvable group,
after T. M. Keller, A linear bound for rho(n), J. Algebra 178 (1995), 643-652.
The constant is 4.

* `extract`: a prime-minimal solvable group carries a tower of elementary abelian
  subgroups, one for each prime, with a level function.
* `Tower.rank`: a subgroup at level 2 has order at least `q ^ r` for some prime `r` of the tower.
* `step`, `cut`: pass to a smaller tower that commutes with one element at each level-`s` prime.
* `chain`: commuting elements of prime order for all primes at even levels from 2 on.
* `tower_bound`: levels 0, levels 1, even levels and odd levels each give at most `m` primes.
-/


namespace OMA.P_mo_275054_R1_H3_R1_H1_R1_H3

section Hall
open scoped commutatorElement

lemma map_subtype_normal_of_char {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (K : Subgroup N) [hK : K.Characteristic] : (K.map N.subtype).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ g
  refine ⟨MulAut.conjNormal g x, ?_, rfl⟩
  have hfixed : K.comap (MulAut.conjNormal g).toMonoidHom = K :=
    hK.fixed (MulAut.conjNormal g)
  have hmem : x ∈ K.comap (MulAut.conjNormal g).toMonoidHom := hfixed.symm ▸ hx
  exact hmem

/-- Every minimal normal subgroup of a finite solvable group is a `p`-group for some prime `p`. -/
lemma minimal_normal_isPGroup {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ N → K = N) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p N := by
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hne
  have hcomm_lt : commutator N < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial N
  have : (commutator N).Characteristic := Subgroup.commutator_characteristic ⊤ ⊤
  have hcomm_norm : ((commutator N).map N.subtype).Normal :=
    map_subtype_normal_of_char N (commutator N)
  have hcomm_le : (commutator N).map N.subtype ≤ N := Subgroup.map_subtype_le _
  have hcomm_bot : (commutator N).map N.subtype = ⊥ := by
    by_contra hne'
    have heq := hmin _ hcomm_norm hne' hcomm_le
    apply hcomm_lt.ne
    rw [eq_top_iff]
    intro x _
    have hx : (x : G) ∈ (commutator N).map N.subtype := heq.symm ▸ x.2
    obtain ⟨y, hy, hyx⟩ := hx
    exact (N.subtype_injective hyx) ▸ hy
  have hcomm_eq_bot : commutator N = ⊥ :=
    Subgroup.map_subtype_inj.mp (hcomm_bot.trans (Subgroup.map_bot N.subtype).symm)
  have hcomm : ∀ a b : N, a * b = b * a := by
    intro a b
    have hmem : ⁅a, b⁆ ∈ (⊥ : Subgroup N) :=
      hcomm_eq_bot ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [Subgroup.mem_bot, commutatorElement_def, mul_assoc, ← mul_inv_rev, mul_inv_eq_one] at hmem
    exact hmem
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hcomm }
  have hcard_gt : 1 < Nat.card N := Finite.one_lt_card
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard_gt.ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p N))
  have hPnorm : P.toSubgroup.Normal := Subgroup.normal_of_isMulCommutative _
  have : P.toSubgroup.Characteristic := Sylow.characteristic_of_normal P hPnorm
  have hPmap_norm : (P.toSubgroup.map N.subtype).Normal :=
    map_subtype_normal_of_char N P.toSubgroup
  have hPcard_dvd : p ∣ Nat.card P := by
    have hcardP : Nat.card P = p ^ (Nat.card N).factorization p := P.card_eq_multiplicity
    rw [hcardP]
    have hpos : 1 ≤ (Nat.card N).factorization p :=
      (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hpdvd
    exact dvd_pow_self p (by omega)
  have hPne : P.toSubgroup.map N.subtype ≠ ⊥ := by
    intro hbot
    have hPbot : P.toSubgroup = ⊥ :=
      Subgroup.map_subtype_inj.mp (hbot.trans (Subgroup.map_bot N.subtype).symm)
    have hcard1 : Nat.card P = 1 := by
      rw [hPbot]
      exact Nat.card_unique
    rw [hcard1] at hPcard_dvd
    exact hp.not_dvd_one hPcard_dvd
  have hPeq := hmin _ hPmap_norm hPne (Subgroup.map_subtype_le _)
  have hPtop : P.toSubgroup = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : G) ∈ P.toSubgroup.map N.subtype := hPeq.symm ▸ x.2
    obtain ⟨y, hy, hyx⟩ := hx
    exact (N.subtype_injective hyx) ▸ hy
  refine ⟨p, hp, ?_⟩
  intro x
  have hx : x ∈ P.toSubgroup := hPtop.symm ▸ Subgroup.mem_top x
  obtain ⟨k, hk⟩ := P.isPGroup' ⟨x, hx⟩
  exact ⟨k, congrArg Subtype.val hk⟩

/-- Existence of Hall `π`-subgroups in finite solvable groups, proved by strong induction
on group cardinality via minimal normal subgroups and Schur-Zassenhaus. -/
lemma exists_hall_subgroup (π : ℕ → Prop) :
    ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → Group.IsSolvable G →
      ∃ H : Subgroup G,
        (∀ p ∈ (Nat.card H).primeFactors, π p) ∧
        (∀ p ∈ H.index.primeFactors, ¬ π p) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcardG hsol
    rcases subsingleton_or_nontrivial G with hsub | hnt
    · refine ⟨⊤, ?_, ?_⟩
      · simp
      · simp
    · let X : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊥}
      obtain ⟨N, ⟨hNnorm, hNne⟩, hNmin⟩ := (Set.toFinite X).exists_minimal
        (show X.Nonempty from ⟨⊤, Subgroup.normal_top, top_ne_bot⟩)
      have : N.Normal := hNnorm
      obtain ⟨p, hp, hpN⟩ := minimal_normal_isPGroup N hNne
        (fun K hKn hKne hKle => le_antisymm hKle (hNmin (show K ∈ X from ⟨hKn, hKne⟩) hKle))
      have : Fact p.Prime := ⟨hp⟩
      have hNcard_gt : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hNne
      have hmul : Nat.card (G ⧸ N) * Nat.card N = Nat.card G := N.index_mul_card
      have hlt : Nat.card (G ⧸ N) < n := by
        rw [← hcardG, ← hmul]
        exact lt_mul_of_one_lt_right Nat.card_pos hNcard_gt
      obtain ⟨Q, hQπ, hQidx⟩ := ih _ hlt (G ⧸ N) rfl inferInstance
      let M : Subgroup G := Q.comap (QuotientGroup.mk' N)
      have hNleM : N ≤ M := by
        intro x hx
        change QuotientGroup.mk' N x ∈ Q
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
        exact Q.one_mem
      have hMidx : M.index = Q.index := by
        simpa [M] using Subgroup.index_comap_of_surjective Q (QuotientGroup.mk'_surjective N)
      have hMcard : Nat.card M = Nat.card Q * Nat.card N := by
        have h1 : Nat.card M * M.index = Nat.card G := M.card_mul_index
        have h2 : Nat.card Q * Q.index = Nat.card (G ⧸ N) := Q.card_mul_index
        have h3 : (Nat.card Q * Nat.card N) * Q.index = Nat.card G := by
          calc (Nat.card Q * Nat.card N) * Q.index
              = (Nat.card Q * Q.index) * Nat.card N := by ring
            _ = Nat.card (G ⧸ N) * Nat.card N := by rw [h2]
            _ = Nat.card G := hmul
        rw [hMidx] at h1
        have hQidx_pos : 0 < Q.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        exact Nat.eq_of_mul_eq_mul_right hQidx_pos (h1.trans h3.symm)
      have hNprimes : ∀ q ∈ (Nat.card N).primeFactors, q = p := by
        intro q hq
        obtain ⟨hq', hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
        obtain ⟨k, hk⟩ := hpN.exists_card_eq
        rw [hk] at hqdvd
        exact (Nat.prime_dvd_prime_iff_eq hq' hp).mp (hq'.dvd_of_dvd_pow hqdvd)
      by_cases hπp : π p
      · refine ⟨M, ?_, ?_⟩
        · intro q hq
          rw [hMcard, Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne'] at hq
          rcases Finset.mem_union.mp hq with hqQ | hqN
          · exact hQπ q hqQ
          · exact hNprimes q hqN ▸ hπp
        · rw [hMidx]
          exact hQidx
      · let N' : Subgroup M := N.subgroupOf M
        have : N'.Normal := Subgroup.normal_subgroupOf
        have hN'card : Nat.card N' = Nat.card N := by
          have heq : N'.map M.subtype = N := Subgroup.map_subgroupOf_eq_of_le hNleM
          rw [← heq]
          exact Nat.card_congr (Subgroup.equivMapOfInjective N' M.subtype M.subtype_injective).toEquiv
        have hN'idx : N'.index = Nat.card Q := by
          have h1 := N'.card_mul_index
          rw [hN'card, hMcard, mul_comm] at h1
          exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
        have hcop : Nat.Coprime (Nat.card N') N'.index := by
          rw [hN'card, hN'idx, Nat.coprime_iff_gcd_eq_one]
          by_contra hne1
          obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
          have hqN : q ∈ (Nat.card N).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq, hqdvd.trans (Nat.gcd_dvd_left _ _), Nat.card_pos.ne'⟩
          have hqQ : q ∈ (Nat.card Q).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq, hqdvd.trans (Nat.gcd_dvd_right _ _), Nat.card_pos.ne'⟩
          exact hπp (hNprimes q hqN ▸ hQπ q hqQ)
        obtain ⟨K', hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
        let H : Subgroup G := K'.map M.subtype
        have hHcard : Nat.card H = Nat.card Q := by
          have hK'card : Nat.card K' = N'.index := by
            have h1 : Nat.card N' * Nat.card K' = Nat.card M := by
              rw [← Nat.card_prod]
              exact Nat.card_congr (Equiv.ofBijective _ hcomp)
            have h2 := N'.card_mul_index
            exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
          have hHK' : Nat.card H = Nat.card K' :=
            Nat.card_congr (Subgroup.equivMapOfInjective K' M.subtype M.subtype_injective).symm.toEquiv
          rw [hHK', hK'card, hN'idx]
        have hHidx : H.index = Q.index * Nat.card N := by
          have h1 : Nat.card H * H.index = Nat.card G := H.card_mul_index
          rw [hHcard] at h1
          have h2 : Nat.card Q * (Q.index * Nat.card N) = Nat.card G := by
            calc Nat.card Q * (Q.index * Nat.card N)
                = (Nat.card Q * Q.index) * Nat.card N := by ring
              _ = Nat.card (G ⧸ N) * Nat.card N := by rw [Q.card_mul_index]
              _ = Nat.card G := hmul
          exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
        refine ⟨H, ?_, ?_⟩
        · rw [hHcard]
          exact hQπ
        · intro q hq
          rw [hHidx, Nat.primeFactors_mul Subgroup.index_ne_zero_of_finite Nat.card_pos.ne'] at hq
          rcases Finset.mem_union.mp hq with hqQ | hqN
          · exact hQidx q hqQ
          · exact hNprimes q hqN ▸ hπp

end Hall

section Rank
open Module Module.End

lemma rankK {K W : Type*} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {r p : ℕ} (hr : r.Prime) (hp : (p : K) ≠ 0)
    (a a' b : End K W) (h1 : a * a' = 1) (h2 : a' * a = 1) (ha : a ^ r = 1) (hb : b ^ p = 1)
    (hc : ∀ i j : ℕ, Commute (a ^ i * b * a' ^ i) (a ^ j * b * a' ^ j))
    (hne : a * b ≠ b * a) : r ≤ finrank K W := by
  classical
  by_contra hlt
  have hlt : finrank K W < r := not_le.mp hlt
  have haa : ∀ i : ℕ, a' ^ i * a ^ i = 1 := fun i => by
    rw [← (show Commute a' a from h2.trans h1.symm).mul_pow, h2, one_pow]
  have ha' : a' ^ r = 1 := by
    have := haa r
    rwa [ha, mul_one] at this
  let f : ℕ → End K W := fun i => a ^ i * b * a' ^ i
  have hf : ∀ i, f i ^ p = 1 := by
    intro i
    have : ∀ n : ℕ, f i ^ n = a ^ i * b ^ n * a' ^ i := by
      intro n
      induction n with
      | zero =>
        simp only [pow_zero, mul_one]
        rw [← (show Commute a a' from h1.trans h2.symm).mul_pow, h1, one_pow]
      | succ n ih =>
        rw [pow_succ, ih]
        calc a ^ i * b ^ n * a' ^ i * (a ^ i * b * a' ^ i)
            = a ^ i * b ^ n * (a' ^ i * a ^ i) * b * a' ^ i := by simp only [mul_assoc]
          _ = _ := by rw [haa, mul_one, pow_succ]; simp only [mul_assoc]
    rw [this, hb, mul_one, ← (show Commute a a' from h1.trans h2.symm).mul_pow, h1, one_pow]
  have hss : ∀ i, (f i).IsSemisimple := by
    intro i
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : K) hp one_ne_zero).squarefree ?_
    simp [hf i]
  have heig : ∀ i μ, (f i).maxGenEigenspace μ = (f i).eigenspace μ := fun i μ =>
    (hss i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  have hmaps : ∀ i j φ, Set.MapsTo (f i) ((f j).maxGenEigenspace φ) ((f j).maxGenEigenspace φ) :=
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) φ
  let V : (ℕ → K) → Submodule K W := fun χ => ⨅ i, (f i).maxGenEigenspace (χ i)
  have hind : iSupIndep V := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f hmaps
  have htop : ⨆ χ, V χ = ⊤ := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f hmaps
    (fun i => Module.End.iSup_maxGenEigenspace_eq_top (f i))
  have hV : ∀ χ v, v ∈ V χ ↔ ∀ i, f i v = χ i • v := by
    intro χ v
    simp only [V, Submodule.mem_iInf, heig, Module.End.mem_eigenspace_iff]
  have hshift : ∀ i v, f i (a' v) = a' (f (i+1) v) := by
    intro i v
    have : f i * a' = a' * f (i+1) := by
      simp only [f]
      have e : a' * a ^ (i+1) = a ^ i := by rw [pow_succ', ← mul_assoc, h2, one_mul]
      calc a ^ i * b * a' ^ i * a' = a ^ i * b * a' ^ (i+1) := by rw [pow_succ]; simp only [mul_assoc]
        _ = (a' * a ^ (i+1)) * b * a' ^ (i+1) := by rw [e]
        _ = _ := by simp only [mul_assoc]
    exact LinearMap.congr_fun this v
  have hinj : ∀ v, a' v = 0 → v = 0 := by
    intro v hv
    have := LinearMap.congr_fun h1 v
    simp only [Module.End.mul_apply, hv, map_zero, Module.End.one_apply] at this
    exact this.symm
  have hstep : ∀ χ, V χ ≠ ⊥ → V (fun n => χ (n+1)) ≠ ⊥ := by
    intro χ h
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h
    refine (Submodule.ne_bot_iff _).mpr ⟨a' v, ?_, fun h => hv0 (hinj v h)⟩
    rw [hV] at hv ⊢
    intro i
    rw [hshift, hv, map_smul]
  have hstepn : ∀ j : ℕ, ∀ χ, V χ ≠ ⊥ → V (fun n => χ (n+j)) ≠ ⊥ := by
    intro j
    induction j with
    | zero => intro χ h; simpa using h
    | succ j ih =>
      intro χ h
      have := hstep _ (ih χ h)
      have e : (fun n => χ (n + (j+1))) = fun n => χ (n + 1 + j) := by
        funext n; congr 1; omega
      rw [e]; exact this
  have hfr : ∀ i, f (i + r) = f i := by
    intro i
    simp only [f, pow_add, ha, ha', mul_one]
  have hper : ∀ χ, V χ ≠ ⊥ → ∀ n, χ (n + r) = χ n := by
    intro χ h n
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h
    rw [hV] at hv
    have h1 := hv (n+r)
    rw [hfr, hv n] at h1
    exact (smul_left_injective K hv0 h1).symm
  have hperm : ∀ χ, V χ ≠ ⊥ → ∀ m n, χ (n + m * r) = χ n := by
    intro χ h m
    induction m with
    | zero => intro n; rw [Nat.zero_mul, Nat.add_zero]
    | succ m ih => intro n; rw [Nat.succ_mul, ← add_assoc, hper χ h, ih]
  have hconst : ∀ χ, V χ ≠ ⊥ → ∀ n, χ (n+1) = χ n := by
    intro χ h
    by_contra hnc
    let g : Fin r → {χ // V χ ≠ ⊥} := fun j => ⟨fun n => χ (n + j), hstepn j χ h⟩
    have key : ∀ i j : ℕ, i < j → j < r → (fun n => χ (n+i)) = (fun n => χ (n+j)) → False := by
      intro i j hij hj he
      apply hnc
      have hd : ∀ n, χ (n + (j - i)) = χ n := by
        intro n
        have h1 : χ (n + i * r - i + i) = χ (n + i * r - i + j) := congrFun he (n + i * r - i)
        have hle : i ≤ i * r := Nat.le_mul_of_pos_right _ hr.pos
        rw [show n + i * r - i + i = n + i * r by omega,
          show n + i * r - i + j = (n + (j - i)) + i * r by omega, hperm χ h, hperm χ h] at h1
        exact h1.symm
      have hdm : ∀ m n, χ (n + m * (j - i)) = χ n := by
        intro m
        induction m with
        | zero => intro n; rw [Nat.zero_mul, Nat.add_zero]
        | succ m ih => intro n; rw [Nat.succ_mul, ← add_assoc, hd, ih]
      have hcop : Nat.Coprime (j - i) r :=
        (Nat.coprime_of_lt_prime (by omega) (by omega) hr).symm
      obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hr.one_lt
      intro n
      have e := Nat.div_add_mod ((j - i) * u) r
      rw [hu] at e
      have e2 := mul_comm u (j - i)
      have e3 := mul_comm ((j - i) * u / r) r
      have e4 : n + 1 + (j - i) * u / r * r = n + u * (j - i) := by
        rw [e2, e3]; omega
      show χ (n+1) = χ n
      rw [← hperm χ h ((j - i) * u / r) (n+1), e4, hdm]
    have ginj : Function.Injective g := by
      intro i j hij
      have he : (fun n => χ (n+(i:ℕ))) = (fun n => χ (n+(j:ℕ))) := congrArg Subtype.val hij
      rcases lt_trichotomy (i:ℕ) j with h | h | h
      · exact (key _ _ h j.2 he).elim
      · exact Fin.ext h
      · exact (key _ _ h i.2 he.symm).elim
    letI : Fintype {χ // V χ ≠ ⊥} := hind.fintypeNeBotOfFiniteDimensional
    have := Fintype.card_le_of_injective g ginj
    have h3 := hind.subtype_ne_bot_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  apply hne
  have hff : f 1 = f 0 := by
    have : (⊤ : Submodule K W) ≤ LinearMap.ker (f 1 - f 0) := by
      rw [← htop]
      refine iSup_le fun χ v hv => ?_
      by_cases h : V χ = ⊥
      · rw [h] at hv; rw [(Submodule.mem_bot K).mp hv]; exact zero_mem _
      · rw [hV] at hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, hv, hv, ← zero_add 1, hconst χ h 0, sub_self]
    ext v
    have := LinearMap.mem_ker.mp (this (Submodule.mem_top (x := v)))
    rwa [LinearMap.sub_apply, sub_eq_zero] at this
  simp only [f, pow_one, pow_zero, one_mul, mul_one] at hff
  calc a * b = a * b * (a' * a) := by rw [h2, mul_one]
    _ = (a * b * a') * a := by simp only [mul_assoc]
    _ = b * a := by rw [hff]

lemma rankV {q r p : ℕ} [Fact q.Prime] (hr : r.Prime) (hp : p.Prime) (hpq : p ≠ q)
    {V : Type*} [AddCommGroup V] [Module (ZMod q) V] [Finite V]
    (a a' b : End (ZMod q) V) (h1 : a * a' = 1) (h2 : a' * a = 1) (ha : a ^ r = 1) (hb : b ^ p = 1)
    (hc : ∀ i j : ℕ, Commute (a ^ i * b * a' ^ i) (a ^ j * b * a' ^ j))
    (hne : a * b ≠ b * a) : q ^ r ≤ Nat.card V := by
  haveI : FiniteDimensional (ZMod q) V := Module.Finite.of_finite
  let K := AlgebraicClosure (ZMod q)
  let Φ := Module.End.baseChangeHom (ZMod q) K V
  haveI : CharP K q := inferInstance
  have hpK : (p : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K q]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hp).mp h).symm
  have hΦ : Function.Injective Φ := by
    intro x y hxy
    ext v
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := ZMod q) (B := K) V
    exact LinearMap.congr_fun hxy ((1 : K) ⊗ₜ[ZMod q] v)
  have h := rankK (K := K) hr hpK (Φ a) (Φ a') (Φ b) (by rw [← map_mul, h1, map_one])
    (by rw [← map_mul, h2, map_one]) (by rw [← map_pow, ha, map_one])
    (by rw [← map_pow, hb, map_one])
    (fun i j => by simpa only [map_mul, map_pow] using (hc i j).map Φ)
    (fun h => hne (hΦ (by simpa only [map_mul] using h)))
  rw [Module.finrank_baseChange] at h
  rw [Module.natCard_eq_pow_finrank (K := ZMod q) (V := V), Nat.card_zmod]
  exact Nat.pow_le_pow_right (Nat.Prime.pos Fact.out) h
end Rank

variable {G : Type} [Group G]

def Nrm (A W : Subgroup G) : Prop := ∀ x ∈ A, ∀ y ∈ W, x * y * x⁻¹ ∈ W
def Com (A W : Subgroup G) : Prop := ∀ x ∈ A, ∀ y ∈ W, x * y = y * x

def rho (E T : Subgroup G) (h : Nrm E T) : E →* Monoid.End T where
  toFun x :=
    { toFun := fun y => ⟨x * y * (x:G)⁻¹, h x x.2 y y.2⟩
      map_one' := by ext; simp
      map_mul' := by intro y z; ext; simp [mul_assoc] }
  map_one' := by
    ext y
    show ((1:E):G) * y * ((1:E):G)⁻¹ = y
    simp
  map_mul' := by
    intro x z
    ext y
    show ((x * z : E):G) * y * ((x * z : E):G)⁻¹ = x * (z * y * (z:G)⁻¹) * (x:G)⁻¹
    simp [mul_assoc]

lemma rho_apply (E T : Subgroup G) (h : Nrm E T) (x : E) (y : T) :
    ((rho E T h x y : T) : G) = x * y * (x:G)⁻¹ := rfl

lemma normfix {M : Type*} [CommGroup M] (c : Monoid.End M) {q : ℕ} (hc : c ^ q = 1) (m : M) :
    c (∏ j ∈ Finset.range q, (c ^ j) m) = ∏ j ∈ Finset.range q, (c ^ j) m := by
  rw [map_prod]
  have h1 := Finset.prod_range_succ (fun j => (c ^ j) m) q
  have h2 := Finset.prod_range_succ' (fun j => (c ^ j) m) q
  rw [h1] at h2
  simp only [hc, pow_zero] at h2
  have h3 := mul_right_cancel h2
  rw [h3]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_succ']; rfl

lemma zz {M : Type*} [CommGroup M] (A B : Monoid.End M) (hAB : A * B = B * A) {q : ℕ}
    (hq : q.Prime) (hA : A ^ q = 1) (hB : B ^ q = 1) (h1 : ∀ m, A m = m → m = 1)
    (h2 : ∀ (i : ℕ) (m : M), (A ^ i * B) m = m → m = 1) (m : M) : m ^ q = 1 := by
  have hco : ∀ i, Commute (A ^ i) B := fun i => (show Commute A B from hAB).pow_left i
  have e1 : ∏ i ∈ Finset.range q, ∏ j ∈ Finset.range q, ((A ^ i * B) ^ j) m = 1 := by
    refine Finset.prod_eq_one fun i _ => h2 i _ (normfix _ ?_ m)
    rw [(hco i).mul_pow, hB, mul_one, ← pow_mul, mul_comm, pow_mul, hA, one_pow]
  rw [Finset.prod_comm] at e1
  rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_range.mpr hq.pos)] at e1
  · simpa using e1
  · intro j hj hj0
    have hcop : Nat.Coprime j q :=
      (Nat.coprime_of_lt_prime hj0 (Finset.mem_range.mp hj) hq).symm
    obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq.one_lt
    have e2 : ∀ i, ((A ^ i * B) ^ j) m = ((A ^ j) ^ i) ((B ^ j) m) := by
      intro i
      rw [(hco i).mul_pow, ← pow_mul, ← pow_mul, mul_comm i j]; rfl
    simp only [e2]
    apply h1
    have hfix := normfix (A ^ j) (q := q) (by rw [← pow_mul, mul_comm, pow_mul, hA, one_pow]) ((B ^ j) m)
    set z := ∏ i ∈ Finset.range q, ((A ^ j) ^ i) ((B ^ j) m)
    have hall : ∀ n : ℕ, ((A ^ j) ^ n) z = z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ]; show ((A ^ j) ^ n) ((A ^ j) z) = z; rw [hfix, ih]
    have hAu : A = (A ^ j) ^ u := by
      rw [← pow_mul, ← Nat.div_add_mod (j * u) q, hu, pow_add, pow_mul, hA, one_pow, one_mul, pow_one]
    have := hall u
    rwa [← hAu] at this

lemma mem_centz {T : Subgroup G} {x : G} :
    x ∈ Subgroup.centralizer (T : Set G) ↔ ∀ t ∈ T, x * t = t * x := by
  rw [Subgroup.mem_centralizer_iff]
  exact ⟨fun h t ht => (h t ht).symm, fun h t ht => (h t ht).symm⟩

lemma index_le [Finite G] {E T : Subgroup G} {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q)
    (hE : Com E E) (hEq : ∀ x ∈ E, x ^ q = 1) (hT : Com T T) (hTp : ∀ x ∈ T, x ^ p = 1)
    (hN : Nrm E T) (hT1 : T ≠ ⊥) :
    ∃ F ≤ E, Nat.card E ≤ q * Nat.card F ∧ ∃ t ∈ T, t ≠ 1 ∧ ∀ x ∈ F, x * t = t * x := by
  classical
  obtain ⟨t, ht, ht1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp hT1 : ∃ a : T, a ≠ 1) |>.elim
    (fun a h => (⟨a.1, a.2, fun h' => h (Subtype.ext h')⟩ : ∃ t, t ∈ T ∧ t ≠ 1))
  obtain ⟨F, hF⟩ := (Set.toFinite {F : Subgroup G | F ≤ E ∧ ∃ t ∈ T, t ≠ 1 ∧ ∀ x ∈ F, x * t = t * x}).exists_maximal
    ⟨⊥, bot_le, t, ht, ht1, by simp⟩
  obtain ⟨hFE, t0, ht0, ht01, hFt⟩ := hF.prop
  refine ⟨F, hFE, ?_, t0, ht0, ht01, hFt⟩
  have hmax : ∀ c ∈ E, c ∉ F → ∀ s ∈ T, (∀ x ∈ F, x * s = s * x) → c * s = s * c → s = 1 := by
    intro c hc hcF s hs hFs hcs
    by_contra hs1
    have hle : F ⊔ Subgroup.zpowers c ≤ E := sup_le hFE (by simpa using hc)
    have hcen : F ⊔ Subgroup.zpowers c ≤ Subgroup.centralizer {s} := by
      refine sup_le (fun x hx => ?_) ?_
      · rw [Subgroup.mem_centralizer_singleton_iff]; exact hFs x hx
      · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]; exact hcs
    have := hF.le_of_ge (y := F ⊔ Subgroup.zpowers c) ⟨hle, s, hs, hs1, fun x hx =>
      Subgroup.mem_centralizer_singleton_iff.mp (hcen hx)⟩ le_sup_left
    exact hcF (this (le_sup_right (a := F) (Subgroup.mem_zpowers c)))
  by_contra hcard
  have hcard : q * Nat.card F < Nat.card E := not_le.mp hcard
  obtain ⟨a, haE, haF⟩ : ∃ a ∈ E, a ∉ F := by
    by_contra h
    push Not at h
    have : E = F := le_antisymm h hFE
    rw [this] at hcard
    have := hq.one_lt
    have : 0 < Nat.card F := Nat.card_pos
    nlinarith
  obtain ⟨b, hbE, hbF⟩ : ∃ b ∈ E, ∀ e ∈ F, ∀ i : ℕ, b ≠ e * a ^ i := by
    by_contra h
    push Not at h
    have hs : (E : Set G) ⊆ Set.range (fun z : Fin q × F => (z.2 : G) * a ^ (z.1 : ℕ)) := by
      intro x hx
      obtain ⟨e, he, i, hi⟩ := h x hx
      refine ⟨(⟨i % q, Nat.mod_lt _ hq.pos⟩, ⟨e, he⟩), ?_⟩
      simp only
      rw [hi]
      congr 1
      conv_rhs => rw [← Nat.div_add_mod i q, pow_add, pow_mul, hEq a haE, one_pow, one_mul]
    have h1 := Nat.card_mono (Set.toFinite _) hs
    have h2 := Finite.card_range_le (fun z : Fin q × F => (z.2 : G) * a ^ (z.1 : ℕ))
    rw [Nat.card_prod, Nat.card_fin] at h2
    have h3 : Nat.card (E : Set G) = Nat.card E := rfl
    omega
  -- the fixed subgroup
  let T1 : Subgroup G := T ⊓ Subgroup.centralizer (F : Set G)
  have hN1 : Nrm E T1 := by
    intro x hx y hy
    refine ⟨hN x hx y hy.1, mem_centz.mpr fun f hf => ?_⟩
    have h1 := mem_centz.mp hy.2 f hf
    have h2 := hE x hx f (hFE hf)
    have h3 : x⁻¹ * f = f * x⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_assoc, mul_inv_cancel, mul_one]
    calc x * y * x⁻¹ * f = x * (y * f) * x⁻¹ := by rw [mul_assoc, h3]; simp only [mul_assoc]
      _ = (x * f) * y * x⁻¹ := by rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [h2]; simp only [mul_assoc]
  letI : CommGroup T1 := { (inferInstance : Group T1) with
    mul_comm := fun x y => Subtype.ext (hT x x.2.1 y y.2.1) }
  have hfix : ∀ c : E, (c : G) ∉ F → ∀ m : T1, rho E T1 hN1 c m = m → m = 1 := by
    intro c hc m hm
    have h1 : (c : G) * m * (c : G)⁻¹ = m := congrArg Subtype.val hm
    apply Subtype.ext
    refine hmax c c.2 hc m m.2.1 (fun x hx => (mem_centz.mp m.2.2 x hx).symm) ?_
    exact mul_inv_eq_iff_eq_mul.mp h1
  have hpow : ∀ c : E, (rho E T1 hN1 c) ^ q = 1 := by
    intro c
    rw [← map_pow, show c ^ q = 1 from Subtype.ext (hEq c c.2), map_one]
  have hz := zz (rho E T1 hN1 ⟨a, haE⟩) (rho E T1 hN1 ⟨b, hbE⟩)
    (by rw [← map_mul, ← map_mul]; congr 1; exact Subtype.ext (hE a haE b hbE)) hq (hpow _) (hpow _)
    (hfix _ haF) (fun i m hm => by
      rw [← map_pow, ← map_mul] at hm
      refine hfix _ (fun hmem => ?_) m hm
      have hmem : a ^ i * b ∈ F := hmem
      apply hbF _ hmem ((q-1) * i)
      have e : a ^ i * b = b * a ^ i := hE _ (pow_mem haE i) b hbE
      rw [e, mul_assoc, ← pow_add, show i + (q-1)*i = q * i by
        have := hq.pos
        obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q-1, by omega⟩
        simp; ring, pow_mul, hEq a haE, one_pow, mul_one])
    ⟨t0, ht0, mem_centz.mpr fun x hx => (hFt x hx).symm⟩
  have hz' : t0 ^ q = 1 := congrArg Subtype.val hz
  apply ht01
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hTp t0 ht0)) (orderOf_dvd_of_pow_eq_one hz')
  rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at this
  exact this

structure Tower (S : Finset ℕ) (lev : ℕ → ℕ) (Q : ℕ → Subgroup G) : Prop where
  prime : ∀ p ∈ S, p.Prime
  ne : ∀ p ∈ S, Q p ≠ ⊥
  exp : ∀ p ∈ S, ∀ x ∈ Q p, x ^ p = 1
  nrm : ∀ p ∈ S, ∀ q ∈ S, lev p < lev q → Nrm (Q p) (Q q)
  same : ∀ p ∈ S, ∀ q ∈ S, lev p = lev q → Com (Q p) (Q q)
  irr : ∀ q ∈ S, ∀ W ≤ Q q, (∀ p ∈ S, lev p < lev q → Nrm (Q p) W) → W = ⊥ ∨ W = Q q
  act : ∀ q ∈ S, lev q ≠ 0 → ∃ p ∈ S, lev p + 1 = lev q ∧ ¬ Com (Q p) (Q q)

lemma ne_bot {T : Subgroup G} (h : T ≠ ⊥) : ∃ t ∈ T, t ≠ 1 := by
  by_contra hc
  push Not at hc
  exact h ((Subgroup.eq_bot_iff_forall T).mpr hc)

lemma ne_bot_of {T : Subgroup G} {t : G} (h : t ∈ T) (h1 : t ≠ 1) : T ≠ ⊥ :=
  fun hc => h1 ((Subgroup.eq_bot_iff_forall T).mp hc t h)

lemma Com.symm {A B : Subgroup G} (h : Com A B) : Com B A := fun x hx y hy => (h y hy x hx).symm

lemma Com.mono {A B A' B' : Subgroup G} (h : Com A B) (h1 : A' ≤ A) (h2 : B' ≤ B) : Com A' B' :=
  fun x hx y hy => h x (h1 hx) y (h2 hy)

lemma Com.nrm {A B : Subgroup G} (h : Com A B) : Nrm A B := fun x hx y hy => by
  rw [h x hx y hy, mul_inv_cancel_right]; exact hy

lemma Nrm.mono {A B A' : Subgroup G} (h : Nrm A B) (h1 : A' ≤ A) : Nrm A' B :=
  fun x hx y hy => h x (h1 hx) y hy

lemma Nrm.inv {A B : Subgroup G} (h : Nrm A B) {x y : G} (hx : x ∈ A) (hy : y ∈ B) :
    x⁻¹ * y * x ∈ B := by
  have := h x⁻¹ (inv_mem hx) y hy
  rwa [inv_inv] at this

lemma nrm_centz {A W V : Subgroup G} (h1 : Nrm A W) (h2 : Nrm A V) :
    Nrm A (V ⊓ Subgroup.centralizer (W : Set G)) := by
  intro x hx y hy
  refine ⟨h2 x hx y hy.1, mem_centz.mpr fun w hw => ?_⟩
  have h3 := mem_centz.mp hy.2 _ (h1.inv hx hw)
  calc x * y * x⁻¹ * w = x * (y * (x⁻¹ * w * x)) * x⁻¹ := by group
    _ = _ := by rw [h3]; group

lemma Tower.faith {S : Finset ℕ} {lev : ℕ → ℕ} {Q : ℕ → Subgroup G} (T : Tower S lev Q)
    {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hlt : lev p < lev q) (hnc : ¬ Com (Q p) (Q q))
    {x : G} (hx : x ∈ Q p) (h : ∀ y ∈ Q q, x * y = y * x) : x = 1 := by
  rcases T.irr p hp (Q p ⊓ Subgroup.centralizer (Q q : Set G)) inf_le_left
    (fun r hr hrp => nrm_centz (T.nrm r hr q hq (hrp.trans hlt)) (T.nrm r hr p hp hrp)) with h1 | h1
  · exact (Subgroup.eq_bot_iff_forall _).mp h1 x ⟨hx, mem_centz.mpr h⟩
  · exact (hnc fun a ha => mem_centz.mp ((h1.symm ▸ ha : a ∈ Q p ⊓ Subgroup.centralizer (Q q : Set G)).2)).elim

def lin (q : ℕ) (M : Type*) [CommGroup M] [Module (ZMod q) (Additive M)] :
    Monoid.End M →* Module.End (ZMod q) (Additive M) where
  toFun f := AddMonoidHom.toZModLinearMap q (MonoidHom.toAdditive f)
  map_one' := by ext x; rfl
  map_mul' := by intro f g; ext x; rfl

lemma rankM {M : Type*} [CommGroup M] [Finite M] {q r p : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hp : p.Prime) (hpq : p ≠ q) (hM : ∀ x : M, x ^ q = 1) {E : Type*} [Group E]
    (ρ₀ : E →* Monoid.End M) (a b : E) (ha : a ^ r = 1) (hb : b ^ p = 1)
    (hc : ∀ i j : ℕ, Commute (a ^ i * b * a⁻¹ ^ i) (a ^ j * b * a⁻¹ ^ j))
    (hne : ρ₀ (a * b) ≠ ρ₀ (b * a)) : q ^ r ≤ Nat.card M := by
  haveI : Fact q.Prime := ⟨hq⟩
  letI : Module (ZMod q) (Additive M) := AddCommGroup.zmodModule (n := q) (fun x =>
    congrArg Additive.ofMul (hM (Additive.toMul x)))
  let ρ : E →* Module.End (ZMod q) (Additive M) := (lin q M).comp ρ₀
  haveI : Finite (Additive M) := inferInstanceAs (Finite M)
  refine (rankV (q := q) (r := r) (p := p) (V := Additive M) hr hp hpq (ρ a) (ρ a⁻¹) (ρ b)
    (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one])
    (by rw [← map_pow, ha, map_one]) (by rw [← map_pow, hb, map_one])
    (fun i j => by simpa only [map_mul, map_pow] using (hc i j).map ρ) ?_)
  intro he
  rw [← map_mul, ← map_mul] at he
  apply hne
  ext x
  exact congrArg Additive.toMul (LinearMap.congr_fun he (Additive.ofMul x))

lemma Tower.rank [Finite G] {S : Finset ℕ} {lev : ℕ → ℕ} {Q : ℕ → Subgroup G} (T : Tower S lev Q)
    {q : ℕ} (hq : q ∈ S) (hl : lev q = 2) : ∃ r ∈ S, q ^ r ≤ Nat.card (Q q) := by
  obtain ⟨p, hp, hpl, hpq⟩ := T.act q hq (by omega)
  obtain ⟨r, hr, hrl, hrp⟩ := T.act p hp (by omega)
  refine ⟨r, hr, ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ Q r, ∃ b ∈ Q p, a * b ≠ b * a := by
    by_contra h
    push Not at h
    exact hrp h
  have hn1 : Nrm (Q r) (Q p) := T.nrm r hr p hp (by omega)
  have hn2 : Nrm (Q r) (Q q) := T.nrm r hr q hq (by omega)
  have hn3 : Nrm (Q p) (Q q) := T.nrm p hp q hq (by omega)
  let E : Subgroup G := Subgroup.normalizer (Q q : Set G)
  have hEN : Nrm E (Q q) := fun x hx y hy => (Subgroup.mem_normalizer_iff.mp hx y).mp hy
  have hle : ∀ A : Subgroup G, Nrm A (Q q) → A ≤ E := by
    intro A hA x hx
    refine Subgroup.mem_normalizer_iff.mpr fun y => ⟨hA x hx y, fun h => ?_⟩
    have := hA.inv hx h
    simpa [mul_assoc] using this
  letI : CommGroup (Q q) := { (inferInstance : Group (Q q)) with
    mul_comm := fun x y => Subtype.ext (T.same q hq q hq rfl x.1 x.2 y.1 y.2) }
  let a₀ : E := ⟨a, hle _ hn2 ha⟩
  let b₀ : E := ⟨b, hle _ hn3 hb⟩
  have hconj : ∀ i : ℕ, a ^ i * b * a⁻¹ ^ i ∈ Q p := fun i => by
    have := hn1 (a ^ i) (pow_mem ha i) b hb
    rwa [← inv_pow] at this
  have h := rankM (M := Q q) (T.prime q hq) (T.prime r hr) (T.prime p hp)
    (by rintro rfl; omega) (fun x => Subtype.ext (T.exp q hq _ x.2)) (rho E (Q q) hEN) a₀ b₀
    (Subtype.ext (T.exp r hr a ha)) (Subtype.ext (T.exp p hp b hb))
    (fun i j => Subtype.ext (T.same p hp p hp rfl _ (hconj i) _ (hconj j)))
    (by
      intro he
      have hz : ∀ y ∈ Q q, (a * b) * y * (a * b)⁻¹ = (b * a) * y * (b * a)⁻¹ := by
        intro y hy
        exact congrArg Subtype.val (DFunLike.congr_fun he (⟨y, hy⟩ : Q q))
      have hc : a * b * a⁻¹ * b⁻¹ ∈ Q p := mul_mem (hn1 a ha b hb) (inv_mem hb)
      have h1 := T.faith hp hq (by omega) hpq hc (by
        intro y hy
        have hy' : (b * a)⁻¹ * y * (b * a) ∈ Q q :=
          hEN.inv (mul_mem (hle _ hn3 hb) (hle _ hn2 ha)) hy
        have h2 := hz _ hy'
        have h3 : (a * b * a⁻¹ * b⁻¹) * y * (a * b * a⁻¹ * b⁻¹)⁻¹ = y := by
          calc (a * b * a⁻¹ * b⁻¹) * y * (a * b * a⁻¹ * b⁻¹)⁻¹
              = (a * b) * ((b * a)⁻¹ * y * (b * a)) * (a * b)⁻¹ := by group
            _ = y := by rw [h2]; group
        exact mul_inv_eq_iff_eq_mul.mp h3)
      apply hab
      have h4 := mul_inv_eq_one.mp h1
      exact mul_inv_eq_iff_eq_mul.mp h4)
  exact h

lemma T0lem [Finite G] {R P : Subgroup G} {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p)
    (hR : ∀ x ∈ R, x ^ r = 1) (hP : Com P P) (hPp : ∀ x ∈ P, x ^ p = 1) (hN : Nrm R P)
    (hnc : ∃ x ∈ R, ∃ y ∈ P, x * y ≠ y * x) :
    ∃ T0 ≤ P, T0 ≠ ⊥ ∧ (∀ E : Subgroup G, Nrm E R → Nrm E P → Nrm E T0) ∧
      ∀ y ∈ T0, (∀ x ∈ R, x * y = y * x) → y = 1 := by
  classical
  letI : CommGroup P := { (inferInstance : Group P) with
    mul_comm := fun x y => Subtype.ext (hP x.1 x.2 y.1 y.2) }
  letI : Fintype R := Fintype.ofFinite R
  let N : P →* P := ∏ x : R, (rho R P hN x : P →* P)
  have hNa : ∀ y, N y = ∏ x : R, rho R P hN x y := fun y => by
    exact MonoidHom.finsetProd_apply _ _ _
  have hNx : ∀ (x : R) y, N (rho R P hN x y) = N y := by
    intro x y
    rw [hNa, hNa]
    refine Fintype.prod_bijective (fun z => z * x) (Group.mulRight_bijective x) _ _ fun z => ?_
    rw [map_mul]; rfl
  refine ⟨N.ker.map P.subtype, Subgroup.map_subtype_le _, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    refine ne_bot_of (t := x * y * x⁻¹ * y⁻¹)
      ⟨rho R P hN ⟨x, hx⟩ ⟨y, hy⟩ * (⟨y, hy⟩ : P)⁻¹, ?_, rfl⟩ ?_
    · show _ ∈ N.ker
      rw [MonoidHom.mem_ker, map_mul, hNx, map_inv, mul_inv_cancel]
    · intro h
      exact hxy (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h))
  · intro E hER hEP e he y hy
    obtain ⟨y', hy', rfl⟩ := hy
    refine ⟨rho E P hEP ⟨e, he⟩ y', ?_, rfl⟩
    have hk : N y' = 1 := hy'
    show N (rho E P hEP ⟨e, he⟩ y') = 1
    have : N (rho E P hEP ⟨e, he⟩ y') = rho E P hEP ⟨e, he⟩ (N y') := by
      rw [hNa, hNa, map_prod]
      symm
      have hinj : Function.Injective (fun z : R => (⟨e * z * e⁻¹, hER e he z z.2⟩ : R)) := by
        intro z w h
        have := congrArg Subtype.val h
        exact Subtype.ext (by simpa using this)
      refine Fintype.prod_bijective _ (Finite.injective_iff_bijective.mp hinj) _ _ fun z => ?_
      apply Subtype.ext
      simp only [rho_apply]
      group
    rw [this, hk, map_one]
  · intro y hy hc
    obtain ⟨y', hy', rfl⟩ := hy
    have hk : N y' = 1 := hy'
    rw [hNa, Finset.prod_congr rfl (fun x _ => show rho R P hN x y' = y' from
      Subtype.ext (by rw [rho_apply]; exact mul_inv_eq_iff_eq_mul.mpr (hc x x.2)))] at hk
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at hk
    haveI : Fact r.Prime := ⟨hr⟩
    have hpg : IsPGroup r R := fun x => ⟨1, Subtype.ext (by simpa using hR x x.2)⟩
    obtain ⟨n, hn⟩ := hpg.exists_card_eq
    have hk' : (y' : G) ^ Nat.card R = 1 := congrArg Subtype.val hk
    have hcop : Nat.Coprime p (Nat.card R) := by
      rw [hn]; exact ((Nat.coprime_primes hp hr).mpr hrp.symm).pow_right n
    have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hPp y' y'.2)) (orderOf_dvd_of_pow_eq_one hk')
    rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at this
    exact this

lemma Uiter [Finite G] {p : ℕ} (hp : p.Prime) (T0 : Subgroup G) (hT : Com T0 T0)
    (hTp : ∀ x ∈ T0, x ^ p = 1) (hT0 : T0 ≠ ⊥) (U : ℕ → Subgroup G) (J : Finset ℕ) :
    (∀ q ∈ J, q.Prime) → (∀ q ∈ J, ∀ q' ∈ J, Com (U q) (U q')) →
    (∀ q ∈ J, ∀ x ∈ U q, x ^ q = 1) → (∀ q ∈ J, Nrm (U q) T0) → (p ∈ J → Com (U p) T0) →
    ∃ F : ℕ → Subgroup G, (∀ q ∈ J, F q ≤ U q ∧ Nat.card (U q) ≤ q * Nat.card (F q)) ∧
      ∃ t ∈ T0, t ≠ 1 ∧ ∀ q ∈ J, ∀ x ∈ F q, x * t = t * x := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _
    obtain ⟨t, ht, ht1⟩ := ne_bot hT0
    exact ⟨U, by simp, t, ht, ht1, by simp⟩
  | insert q0 J hq0 ih =>
    intro h1 h2 h3 h4 h5
    obtain ⟨F, hF, t, ht, ht1, hFt⟩ := ih (fun q hq => h1 q (Finset.mem_insert_of_mem hq))
      (fun q hq q' hq' => h2 q (Finset.mem_insert_of_mem hq) q' (Finset.mem_insert_of_mem hq'))
      (fun q hq => h3 q (Finset.mem_insert_of_mem hq)) (fun q hq => h4 q (Finset.mem_insert_of_mem hq))
      (fun h => h5 (Finset.mem_insert_of_mem h))
    have hmem := Finset.mem_insert_self q0 J
    let C : Subgroup G := ⨆ q ∈ J, F q
    let T1 : Subgroup G := T0 ⊓ Subgroup.centralizer (C : Set G)
    have hC : ∀ s, (∀ q ∈ J, ∀ x ∈ F q, x * s = s * x) → s ∈ Subgroup.centralizer (C : Set G) := by
      intro s hs
      have : C ≤ Subgroup.centralizer {s} := iSup₂_le fun q hq x hx =>
        Subgroup.mem_centralizer_singleton_iff.mpr (hs q hq x hx)
      exact mem_centz.mpr fun c hc => (Subgroup.mem_centralizer_singleton_iff.mp (this hc)).symm
    have hC' : ∀ s ∈ Subgroup.centralizer (C : Set G), ∀ q ∈ J, ∀ x ∈ F q, x * s = s * x :=
      fun s hs q hq x hx => (mem_centz.mp hs x (Subgroup.mem_iSup_of_mem q
        (Subgroup.mem_iSup_of_mem hq hx))).symm
    have ht' : t ∈ T1 := ⟨ht, hC t hFt⟩
    have hUC : Com (U q0) C := fun x hx =>
      mem_centz.mp (hC x fun q hq y hy =>
        h2 q (Finset.mem_insert_of_mem hq) q0 hmem y ((hF q hq).1 hy) x hx)
    have hfin : ∃ F0 ≤ U q0, Nat.card (U q0) ≤ q0 * Nat.card F0 ∧ ∃ t ∈ T1, t ≠ 1 ∧
        ∀ x ∈ F0, x * t = t * x := by
      by_cases hpq : p = q0
      · subst hpq
        exact ⟨U p, le_rfl, Nat.le_mul_of_pos_left _ hp.pos, t, ht', ht1,
          fun x hx => h5 hmem x hx t ht⟩
      · exact index_le (h1 q0 hmem) hp hpq (h2 q0 hmem q0 hmem) (h3 q0 hmem)
          (hT.mono inf_le_left inf_le_left) (fun x hx => hTp x hx.1)
          (nrm_centz hUC.nrm (h4 q0 hmem)) (ne_bot_of ht' ht1)
    obtain ⟨F0, hF0, hcard, s, hs, hs1, hFs⟩ := hfin
    refine ⟨fun q => if q = q0 then F0 else F q, ?_, s, hs.1, hs1, ?_⟩
    · intro q hq
      by_cases h : q = q0
      · subst h; simp only [if_true]; exact ⟨hF0, hcard⟩
      · simp only [h, if_false]; exact hF q (Finset.mem_of_mem_insert_of_ne hq h)
    · intro q hq x hx
      by_cases h : q = q0
      · simp only [h, if_true] at hx; exact hFs x hx
      · simp only [h, if_false] at hx
        exact hC' s hs.2 q (Finset.mem_of_mem_insert_of_ne hq h) x hx

lemma step [Finite G] {S : Finset ℕ} {lev : ℕ → ℕ} {Q : ℕ → Subgroup G} (T : Tower S lev Q)
    (s : ℕ) (J : Finset ℕ) (hJS : J ⊆ S) (hJ : ∀ q ∈ J, lev q = s) :
    ∀ n ≤ (S.filter (s ≤ lev ·)).card, ∃ A ⊆ S.filter (s ≤ lev ·), A.card = n ∧
      (∀ p ∈ A, ∀ r ∈ S.filter (s ≤ lev ·), lev r < lev p → r ∈ A) ∧
      ∃ U Q' : ℕ → Subgroup G,
        (∀ q ∈ J, U q ≤ Q q ∧ Nat.card (Q q) ≤ q ^ n * Nat.card (U q)) ∧
        (∀ p ∈ A, Q' p ≤ Q p) ∧ (∀ q ∈ J, ∀ p ∈ A, Com (U q) (Q' p)) ∧
        Tower A (fun p => lev p - s) Q' := by
  classical
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨∅, by simp, rfl, by simp, Q, Q, by simp, by simp, by simp,
      ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
  | succ n ih =>
    intro hn
    obtain ⟨A, hAS, hAn, hdown, U, Q', hU, hQ', hUQ, T'⟩ := ih (by omega)
    set S' := S.filter (s ≤ lev ·) with hS'
    have hmS : ∀ {p}, p ∈ S' → p ∈ S ∧ s ≤ lev p := fun h => Finset.mem_filter.mp h
    have hne : (S' \ A).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hAS]; omega
    obtain ⟨p, hpm, hpmin⟩ := Finset.exists_min_image (S' \ A) lev hne
    obtain ⟨hpS', hpA⟩ := Finset.mem_sdiff.mp hpm
    obtain ⟨hpS, hps⟩ := hmS hpS'
    have hin : ∀ r ∈ S', lev r < lev p → r ∈ A := by
      intro r hr hlt
      by_contra h
      have := hpmin r (Finset.mem_sdiff.mpr ⟨hr, h⟩)
      omega
    have hAle : ∀ r ∈ A, lev r ≤ lev p := by
      intro r hr
      by_contra h
      exact hpA (hdown r hr p hpS' (not_le.mp h))
    -- the starting module
    have hT0 : ∃ T0 ≤ Q p, T0 ≠ ⊥ ∧ (∀ r ∈ A, lev r < lev p → Nrm (Q' r) T0) ∧
        (∀ q ∈ J, Nrm (U q) T0) ∧ (lev p - s ≠ 0 → ∃ r ∈ A, lev r - s + 1 = lev p - s ∧
          ∀ y ∈ T0, (∀ x ∈ Q' r, x * y = y * x) → y = 1) := by
      have hUp : ∀ q ∈ J, Nrm (U q) (Q p) := by
        intro q hq
        have h1 := hJ q hq
        rcases (h1.le.trans hps).lt_or_eq with h | h
        · exact (T.nrm q (hJS hq) p hpS h).mono (hU q hq).1
        · exact (T.same q (hJS hq) p hpS h).nrm.mono (hU q hq).1
      have hQp : ∀ r ∈ A, lev r < lev p → Nrm (Q' r) (Q p) := fun r hr h =>
        (T.nrm r (hmS (hAS hr)).1 p hpS h).mono (hQ' r hr)
      by_cases hl : lev p - s = 0
      · exact ⟨Q p, le_rfl, T.ne p hpS, hQp, hUp, fun h => (h hl).elim⟩
      · obtain ⟨r, hrS, hrl, hrp⟩ := T.act p hpS (by omega)
        have hrA : r ∈ A := hin r (Finset.mem_filter.mpr ⟨hrS, by omega⟩) (by omega)
        have hnc : ∃ x ∈ Q' r, ∃ y ∈ Q p, x * y ≠ y * x := by
          obtain ⟨x, hx, hx1⟩ := ne_bot (T'.ne r hrA)
          by_contra h
          push Not at h
          exact hx1 (T.faith hrS hpS (by omega) hrp (hQ' r hrA hx) (h x hx))
        obtain ⟨T0, h1, h2, h3, h4⟩ := T0lem (T.prime r hrS) (T.prime p hpS)
          (by rintro rfl; omega) (T'.exp r hrA) (T.same p hpS p hpS rfl) (T.exp p hpS)
          (hQp r hrA (by omega)) hnc
        refine ⟨T0, h1, h2, ?_, ?_, fun _ => ⟨r, hrA, by have := (hmS (hAS hrA)).2; omega, h4⟩⟩
        · intro r' hr' hlt
          refine h3 _ ?_ (hQp r' hr' hlt)
          rcases (show lev r' ≤ lev r by omega).lt_or_eq with h | h
          · exact T'.nrm r' hr' r hrA (by
              have := (hmS (hAS hr')).2
              show lev r' - s < lev r - s
              omega)
          · exact (T'.same r' hr' r hrA (by show lev r' - s = lev r - s; rw [h])).nrm
        · intro q hq
          exact h3 _ (hUQ q hq r hrA).nrm (hUp q hq)
    obtain ⟨T0, hT0p, hT0ne, hT0N, hT0U, hT0act⟩ := hT0
    have hUU : ∀ q ∈ J, ∀ q' ∈ J, Com (U q) (U q') := fun q hq q' hq' =>
      (T.same q (hJS hq) q' (hJS hq') (by rw [hJ q hq, hJ q' hq'])).mono (hU q hq).1 (hU q' hq').1
    obtain ⟨F, hF, t, ht, ht1, hFt⟩ := Uiter (T.prime p hpS) T0
      ((T.same p hpS p hpS rfl).mono hT0p hT0p) (fun x hx => T.exp p hpS x (hT0p hx)) hT0ne U J
      (fun q hq => T.prime q (hJS hq)) hUU (fun q hq x hx => T.exp q (hJS hq) x ((hU q hq).1 hx))
      hT0U (fun h => (T.same p hpS p hpS rfl).mono (hU p h).1 hT0p)
    let C : Subgroup G := ⨆ q ∈ J, F q
    have hC : ∀ s, (∀ q ∈ J, ∀ x ∈ F q, x * s = s * x) → s ∈ Subgroup.centralizer (C : Set G) := by
      intro s hs
      have : C ≤ Subgroup.centralizer {s} := iSup₂_le fun q hq x hx =>
        Subgroup.mem_centralizer_singleton_iff.mpr (hs q hq x hx)
      exact mem_centz.mpr fun c hc => (Subgroup.mem_centralizer_singleton_iff.mp (this hc)).symm
    have hC' : ∀ s ∈ Subgroup.centralizer (C : Set G), ∀ q ∈ J, ∀ x ∈ F q, x * s = s * x :=
      fun s hs q hq x hx => (mem_centz.mp hs x (Subgroup.mem_iSup_of_mem q
        (Subgroup.mem_iSup_of_mem hq hx))).symm
    let T1 : Subgroup G := T0 ⊓ Subgroup.centralizer (C : Set G)
    have hT1ne : T1 ≠ ⊥ := ne_bot_of (t := t) ⟨ht, hC t hFt⟩ ht1
    have hT1N : ∀ r ∈ A, lev r < lev p → Nrm (Q' r) T1 := by
      intro r hr hlt
      have hcom : Com (Q' r) C := fun x hx => mem_centz.mp (hC x fun q hq y hy =>
        hUQ q hq r hr y ((hF q hq).1 hy) x hx)
      exact nrm_centz hcom.nrm (hT0N r hr hlt)
    obtain ⟨W, hW⟩ := (Set.toFinite {W : Subgroup G | W ≤ T1 ∧ W ≠ ⊥ ∧
      ∀ r ∈ A, lev r < lev p → Nrm (Q' r) W}).exists_minimal ⟨T1, le_rfl, hT1ne, hT1N⟩
    obtain ⟨hW1, hWne, hWN⟩ := hW.prop
    have hWp : W ≤ Q p := (hW1.trans inf_le_left).trans hT0p
    let Q2 : ℕ → Subgroup G := fun r => if r = p then W else Q' r
    have hQ2p : Q2 p = W := if_pos rfl
    have hQ2 : ∀ r ∈ A, Q2 r = Q' r := fun r hr => if_neg (by rintro rfl; exact hpA hr)
    have hQ2le : ∀ r ∈ insert p A, Q2 r ≤ Q r := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rw [hQ2p]; exact hWp
      · rw [hQ2 r hr]; exact hQ' r hr
    have hins : insert p A ⊆ S' := Finset.insert_subset hpS' hAS
    have hiS : ∀ r ∈ insert p A, r ∈ S := fun r hr => (hmS (hins hr)).1
    have hilev : ∀ r ∈ insert p A, s ≤ lev r := fun r hr => (hmS (hins hr)).2
    refine ⟨insert p A, hins, by rw [Finset.card_insert_of_notMem hpA, hAn], ?_, F, Q2, ?_, hQ2le, ?_, ?_⟩
    · intro a ha r hr hlt
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hin r hr hlt)
      · exact Finset.mem_insert_of_mem (hdown a ha r hr hlt)
    · intro q hq
      refine ⟨(hF q hq).1.trans (hU q hq).1, (hU q hq).2.trans ?_⟩
      calc q ^ n * Nat.card (U q) ≤ q ^ n * (q * Nat.card (F q)) := Nat.mul_le_mul_left _ (hF q hq).2
        _ = _ := by ring
    · intro q hq r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rw [hQ2p]; exact fun x hx y hy => hC' y (hW1 hy).2 q hq x hx
      · rw [hQ2 r hr]; exact (hUQ q hq r hr).mono (hF q hq).1 le_rfl
    · refine ⟨fun r hr => T.prime r (hiS r hr), ?_, fun r hr x hx => T.exp r (hiS r hr) x (hQ2le r hr hx),
        ?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · rw [hQ2p]; exact hWne
        · rw [hQ2 r hr]; exact T'.ne r hr
      · intro a ha b hb hlt
        have hlt : lev a - s < lev b - s := hlt
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · rcases Finset.mem_insert.mp ha with rfl | ha
          · exact (lt_irrefl _ hlt).elim
          · rw [hQ2p, hQ2 a ha]; exact hWN a ha (by omega)
        · rcases Finset.mem_insert.mp ha with rfl | ha
          · have := hAle b hb'; omega
          · rw [hQ2 a ha, hQ2 b hb']; exact T'.nrm a ha b hb' hlt
      · intro a ha b hb he
        have he : lev a - s = lev b - s := he
        have h1 := hilev a ha
        have h2 := hilev b hb
        exact (T.same a (hiS a ha) b (hiS b hb) (by omega)).mono (hQ2le a ha) (hQ2le b hb)
      · intro b hb V hV hVN
        rcases Finset.mem_insert.mp hb with rfl | hb
        · rw [hQ2p] at hV ⊢
          by_cases hVb : V = ⊥
          · exact Or.inl hVb
          · refine Or.inr (le_antisymm hV (hW.le_of_le ⟨hV.trans hW1, hVb, fun r hr hlt => ?_⟩ hV))
            have := hVN r (Finset.mem_insert_of_mem hr) (by
              have := hilev r (Finset.mem_insert_of_mem hr)
              show lev r - s < lev b - s
              omega)
            rwa [hQ2 r hr] at this
        · rw [hQ2 b hb] at hV ⊢
          refine T'.irr b hb V hV fun a ha hlt => ?_
          have := hVN a (Finset.mem_insert_of_mem ha) hlt
          rwa [hQ2 a ha] at this
      · intro b hb hl
        rcases Finset.mem_insert.mp hb with rfl | hb
        · obtain ⟨r, hr, hrl, hract⟩ := hT0act hl
          refine ⟨r, Finset.mem_insert_of_mem hr, hrl, ?_⟩
          rw [hQ2 r hr, hQ2p]
          intro hcom
          obtain ⟨w, hw, hw1⟩ := ne_bot hWne
          exact hw1 (hract w (hW1 hw).1 fun x hx => hcom x hx w hw)
        · obtain ⟨r, hr, hrl, hrn⟩ := T'.act b hb hl
          exact ⟨r, Finset.mem_insert_of_mem hr, hrl, by rwa [hQ2 r hr, hQ2 b hb]⟩

lemma cut [Finite G] {S : Finset ℕ} {lev : ℕ → ℕ} {Q : ℕ → Subgroup G} (T : Tower S lev Q)
    (s : ℕ) (J : Finset ℕ) (hJS : J ⊆ S) (hJ : ∀ q ∈ J, lev q = s) (k : ℕ) (hk : S.card ≤ k)
    (hJk : ∀ q ∈ J, q ^ k < Nat.card (Q q)) :
    ∃ (x : ℕ → G) (Q' : ℕ → Subgroup G), (∀ q ∈ J, x q ∈ Q q ∧ x q ≠ 1) ∧
      (∀ p ∈ S.filter (s ≤ lev ·), Q' p ≤ Q p ∧ ∀ q ∈ J, ∀ y ∈ Q' p, x q * y = y * x q) ∧
      Tower (S.filter (s ≤ lev ·)) (fun p => lev p - s) Q' := by
  classical
  obtain ⟨A, hAS, hAn, -, U, Q', hU, hQ', hUQ, T'⟩ := step T s J hJS hJ _ le_rfl
  obtain rfl := Finset.eq_of_subset_of_card_le hAS hAn.ge
  have hx : ∀ q, ∃ x : G, q ∈ J → x ∈ U q ∧ x ≠ 1 := by
    intro q
    by_cases hq : q ∈ J
    · have h1 : U q ≠ ⊥ := by
        intro hb
        have h2 := (hU q hq).2
        rw [hb, Subgroup.card_bot, mul_one] at h2
        have h3 : q ^ (S.filter (s ≤ lev ·)).card ≤ q ^ k :=
          Nat.pow_le_pow_right (T.prime q (hJS hq)).pos ((Finset.card_filter_le _ _).trans hk)
        have := hJk q hq
        omega
      obtain ⟨x, hx, hx1⟩ := ne_bot h1
      exact ⟨x, fun _ => ⟨hx, hx1⟩⟩
    · exact ⟨1, fun h => (hq h).elim⟩
  choose x hx using hx
  exact ⟨x, Q', fun q hq => ⟨(hU q hq).1 (hx q hq).1, (hx q hq).2⟩,
    fun p hp => ⟨hQ' p hp, fun q hq y hy => hUQ q hq p hp _ (hx q hq).1 y hy⟩, T'⟩

lemma chain [Finite G] (k : ℕ) : ∀ (L : ℕ) (S : Finset ℕ) (lev : ℕ → ℕ) (Q : ℕ → Subgroup G),
    Tower S lev Q → (∀ p ∈ S, lev p < L) → S.card ≤ k → (∀ p ∈ S, k < p) →
    ∃ y : ℕ → G, (∀ p ∈ S, 2 ≤ lev p → Even (lev p) → y p ∈ Q p ∧ y p ≠ 1) ∧
      ∀ p ∈ S, ∀ q ∈ S, 2 ≤ lev p → Even (lev p) → 2 ≤ lev q → Even (lev q) →
        y p * y q = y q * y p := by
  classical
  intro L
  induction L with
  | zero =>
    intro S lev Q _ hL _ _
    exact ⟨fun _ => 1, fun p hp => (Nat.not_lt_zero _ (hL p hp)).elim, by simp⟩
  | succ L ih =>
    intro S lev Q T hL hSk hk
    let J := S.filter (lev · = 2)
    have hJ : ∀ q ∈ J, q ∈ S ∧ lev q = 2 := fun q hq => Finset.mem_filter.mp hq
    obtain ⟨x, Q', hx, hQ', T'⟩ := cut T 2 J (Finset.filter_subset _ _) (fun q hq => (hJ q hq).2) k hSk
      (fun q hq => by
        obtain ⟨r, hr, h⟩ := T.rank (hJ q hq).1 (hJ q hq).2
        exact (Nat.pow_lt_pow_right (T.prime q (hJ q hq).1).one_lt (hk r hr)).trans_le h)
    obtain ⟨y, hy, hyc⟩ := ih _ _ Q' T' (by
        intro p hp
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        have := hL p h1
        show lev p - 2 < L
        omega) ((Finset.card_filter_le _ _).trans hSk) (fun p hp => hk p (Finset.mem_filter.mp hp).1)
    have hf : ∀ p ∈ S, 2 ≤ lev p → Even (lev p) → lev p ≠ 2 →
        p ∈ S.filter (2 ≤ lev ·) ∧ 2 ≤ lev p - 2 ∧ Even (lev p - 2) := by
      intro p hp h2 he hn
      obtain ⟨m, hm⟩ := he
      exact ⟨Finset.mem_filter.mpr ⟨hp, h2⟩, by omega, ⟨m - 1, by omega⟩⟩
    have hJm : ∀ p ∈ S, lev p = 2 → p ∈ J := fun p hp h => Finset.mem_filter.mpr ⟨hp, h⟩
    have hmix : ∀ p ∈ S, ∀ q ∈ S, lev p = 2 → 2 ≤ lev q → Even (lev q) → lev q ≠ 2 →
        x p * y q = y q * x p := by
      intro p hp q hq h1 h2 h3 h4
      obtain ⟨a, b, c⟩ := hf q hq h2 h3 h4
      exact (hQ' q a).2 p (hJm p hp h1) _ (hy q a b c).1
    refine ⟨fun p => if lev p = 2 then x p else y p, ?_, ?_⟩
    · intro p hp h2 he
      by_cases h : lev p = 2
      · simp only [h, if_true]; exact hx p (hJm p hp h)
      · simp only [h, if_false]
        obtain ⟨a, b, c⟩ := hf p hp h2 he h
        exact ⟨(hQ' p a).1 (hy p a b c).1, (hy p a b c).2⟩
    · intro p hp q hq hp2 hpe hq2 hqe
      by_cases h : lev p = 2 <;> by_cases h' : lev q = 2
      · simp only [h, h', if_true]
        exact T.same p hp q hq (h.trans h'.symm) _ (hx p (hJm p hp h)).1 _ (hx q (hJm q hq h')).1
      · simp only [h, h', if_true, if_false]; exact hmix p hp q hq h hq2 hqe h'
      · simp only [h, h', if_true, if_false]; exact (hmix q hq p hp h' hp2 hpe h).symm
      · simp only [h, h', if_false]
        obtain ⟨a, b, c⟩ := hf p hp hp2 hpe h
        obtain ⟨a', b', c'⟩ := hf q hq hq2 hqe h'
        exact hyc p a q a' b c b' c'

lemma count [Finite G] {m : ℕ} (hm : ∀ g : G, (orderOf g).primeFactors.card ≤ m) (F : Finset ℕ)
    (y : ℕ → G) (hp : ∀ p ∈ F, p.Prime) (h1 : ∀ p ∈ F, y p ≠ 1) (h2 : ∀ p ∈ F, y p ^ p = 1)
    (hc : ∀ p ∈ F, ∀ q ∈ F, y p * y q = y q * y p) : F.card ≤ m := by
  classical
  have key : ∀ F' ⊆ F, ∃ g : G, (∀ z, (∀ p ∈ F', z * y p = y p * z) → z * g = g * z) ∧
      orderOf g = ∏ p ∈ F', p := by
    intro F'
    induction F' using Finset.induction_on with
    | empty => intro _; exact ⟨1, by simp, by simp⟩
    | insert a F' ha ih =>
      intro hs
      obtain ⟨g, hg, hgo⟩ := ih fun x hx => hs (Finset.mem_insert_of_mem hx)
      have haF := hs (Finset.mem_insert_self a F')
      have hoa : orderOf (y a) = a := by
        haveI : Fact a.Prime := ⟨hp a haF⟩
        exact orderOf_eq_prime (h2 a haF) (h1 a haF)
      refine ⟨y a * g, ?_, ?_⟩
      · intro z hz
        have e1 := hz a (Finset.mem_insert_self a F')
        have e2 := hg z fun p hp => hz p (Finset.mem_insert_of_mem hp)
        rw [← mul_assoc, e1, mul_assoc, e2, mul_assoc]
      · have hcm : Commute (y a) g := hg _ fun p hp => hc a haF p (hs (Finset.mem_insert_of_mem hp))
        rw [hcm.orderOf_mul_eq_mul_orderOf_of_coprime, hoa, hgo, Finset.prod_insert ha]
        rw [hoa, hgo]
        refine Nat.Coprime.prod_right fun p hp' => ?_
        exact (Nat.coprime_primes (hp a haF) (hp p (hs (Finset.mem_insert_of_mem hp')))).mpr
          (by rintro rfl; exact ha hp')
  obtain ⟨g, -, hg⟩ := key F subset_rfl
  have := hm g
  rwa [hg, Nat.primeFactors_prod hp] at this

lemma tower_bound [Finite G] {S : Finset ℕ} {lev : ℕ → ℕ} {Q : ℕ → Subgroup G} (T : Tower S lev Q)
    (hk : ∀ p ∈ S, S.card < p) {m : ℕ} (hm : ∀ g : G, (orderOf g).primeFactors.card ≤ m) :
    S.card ≤ 4 * m := by
  classical
  have hlayer : ∀ l, (S.filter (lev · = l)).card ≤ m := by
    intro l
    have hx : ∀ q, ∃ x : G, q ∈ S → x ∈ Q q ∧ x ≠ 1 := by
      intro q
      by_cases hq : q ∈ S
      · obtain ⟨x, hx, hx1⟩ := ne_bot (T.ne q hq)
        exact ⟨x, fun _ => ⟨hx, hx1⟩⟩
      · exact ⟨1, fun h => (hq h).elim⟩
    choose x hx using hx
    have hf : ∀ p ∈ S.filter (lev · = l), p ∈ S ∧ lev p = l := fun p hp => Finset.mem_filter.mp hp
    exact count hm _ x (fun p hp => T.prime p (hf p hp).1) (fun p hp => (hx p (hf p hp).1).2)
      (fun p hp => T.exp p (hf p hp).1 _ (hx p (hf p hp).1).1)
      (fun p hp q hq => T.same p (hf p hp).1 q (hf q hq).1 ((hf p hp).2.trans (hf q hq).2.symm) _
        (hx p (hf p hp).1).1 _ (hx q (hf q hq).1).1)
  have heven : ∀ (S' : Finset ℕ) (lev' : ℕ → ℕ) (Q' : ℕ → Subgroup G), Tower S' lev' Q' →
      S'.card ≤ S.card → S' ⊆ S → (S'.filter (fun p => 2 ≤ lev' p ∧ Even (lev' p))).card ≤ m := by
    intro S' lev' Q' T' h1 h2
    obtain ⟨y, hy, hyc⟩ := chain S.card (S'.sup lev' + 1) S' lev' Q' T'
      (fun p hp => Nat.lt_succ_of_le (Finset.le_sup hp)) h1 (fun p hp => hk p (h2 hp))
    have hf : ∀ p ∈ S'.filter (fun p => 2 ≤ lev' p ∧ Even (lev' p)),
        p ∈ S' ∧ 2 ≤ lev' p ∧ Even (lev' p) := fun p hp => Finset.mem_filter.mp hp
    exact count hm _ y (fun p hp => T'.prime p (hf p hp).1)
      (fun p hp => (hy p (hf p hp).1 (hf p hp).2.1 (hf p hp).2.2).2)
      (fun p hp => T'.exp p (hf p hp).1 _ (hy p (hf p hp).1 (hf p hp).2.1 (hf p hp).2.2).1)
      (fun p hp q hq => hyc p (hf p hp).1 q (hf q hq).1 (hf p hp).2.1 (hf p hp).2.2 (hf q hq).2.1
        (hf q hq).2.2)
  obtain ⟨-, Q', -, -, T'⟩ := cut T 1 ∅ (by simp) (by simp) S.card le_rfl (by simp)
  have e1 := heven S lev Q T le_rfl subset_rfl
  have e2 := heven _ _ Q' T' (Finset.card_filter_le _ _) (Finset.filter_subset _ _)
  have hsub : S ⊆ (S.filter (lev · = 0) ∪ S.filter (lev · = 1)) ∪
      (S.filter (fun p => 2 ≤ lev p ∧ Even (lev p)) ∪
        (S.filter (1 ≤ lev ·)).filter (fun p => 2 ≤ lev p - 1 ∧ Even (lev p - 1))) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, hp, true_and]
    rcases Nat.even_or_odd' (lev p) with ⟨c, h | h⟩
    · by_cases hc : c = 0
      · left; left; omega
      · right; left; exact ⟨by omega, ⟨c, by omega⟩⟩
    · by_cases hc : c = 0
      · left; right; omega
      · right; right; exact ⟨by omega, by omega, ⟨c, by omega⟩⟩
  have h0 := hlayer 0
  have h1 := hlayer 1
  have := Finset.card_le_card hsub
  have a1 := Finset.card_union_le (S.filter (lev · = 0) ∪ S.filter (lev · = 1))
    (S.filter (fun p => 2 ≤ lev p ∧ Even (lev p)) ∪
        (S.filter (1 ≤ lev ·)).filter (fun p => 2 ≤ lev p - 1 ∧ Even (lev p - 1)))
  have a2 := Finset.card_union_le (S.filter (lev · = 0)) (S.filter (lev · = 1))
  have a3 := Finset.card_union_le (S.filter (fun p => 2 ≤ lev p ∧ Even (lev p)))
        ((S.filter (1 ≤ lev ·)).filter (fun p => 2 ≤ lev p - 1 ∧ Even (lev p - 1)))
  omega

open scoped commutatorElement

lemma nrm_le {A W : Subgroup G} : Nrm A W ↔ A ≤ Subgroup.normalizer (W : Set G) := by
  constructor
  · intro hA x hx
    refine Subgroup.mem_normalizer_iff.mpr fun y => ⟨hA x hx y, fun h => ?_⟩
    have := hA.inv hx h
    simpa [mul_assoc] using this
  · intro h x hx y hy
    exact (Subgroup.mem_normalizer_iff.mp (h hx) y).mp hy

lemma mem_prod {L V : Subgroup G} (h : Nrm L V) {x : G} (hx : x ∈ L ⊔ V) :
    ∃ l ∈ L, ∃ v ∈ V, x = l * v := by
  let P : Subgroup G :=
    { carrier := {x | ∃ l ∈ L, ∃ v ∈ V, x = l * v}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨l, hl, v, hv, rfl⟩ ⟨l', hl', v', hv', rfl⟩
        exact ⟨l * l', mul_mem hl hl', l'⁻¹ * v * l' * v', mul_mem (h.inv hl' hv) hv', by group⟩
      inv_mem' := by
        rintro _ ⟨l, hl, v, hv, rfl⟩
        exact ⟨l⁻¹, inv_mem hl, l * v⁻¹ * l⁻¹, h l hl _ (inv_mem hv), by group⟩ }
  have h1 : L ⊔ V ≤ P := sup_le (fun l hl => ⟨l, hl, 1, one_mem _, by simp⟩)
    (fun v hv => ⟨1, one_mem _, v, hv, by simp⟩)
  exact h1 hx

lemma pf_mono [Finite G] {A B : Subgroup G} (h : A ≤ B) :
    (Nat.card A).primeFactors ⊆ (Nat.card B).primeFactors :=
  Nat.primeFactors_mono (Subgroup.card_dvd_of_le h) Nat.card_pos.ne'

lemma minV [Finite G] [Group.IsSolvable G] (H : Subgroup G) (hH : H ≠ ⊥) :
    ∃ (V : Subgroup G) (p : ℕ), V ≤ H ∧ V ≠ ⊥ ∧ Nrm H V ∧ p.Prime ∧ Com V V ∧
      (∀ x ∈ V, x ^ p = 1) ∧ p ∣ Nat.card V ∧
      ∀ W ≤ V, W ≠ ⊥ → Nrm H W → W = V := by
  classical
  obtain ⟨V, hV⟩ := (Set.toFinite {V : Subgroup G | V ≤ H ∧ V ≠ ⊥ ∧ Nrm H V}).exists_minimal
    ⟨H, le_rfl, hH, fun x hx y hy => mul_mem (mul_mem hx hy) (inv_mem hx)⟩
  obtain ⟨hVH, hVne, hVN⟩ := hV.prop
  have hmin : ∀ W ≤ V, W ≠ ⊥ → Nrm H W → W = V := fun W hW h1 h2 =>
    le_antisymm hW (hV.le_of_le ⟨hW.trans hVH, h1, h2⟩ hW)
  have hcomm : Com V V := by
    have hlt : ⁅V, V⁆ < V := Group.IsSolvable.commutator_lt_of_ne_bot hVne
    have hb : ⁅V, V⁆ = ⊥ := by
      by_contra hne
      refine hlt.ne (hmin _ hlt.le hne fun x hx y hy => ?_)
      have hm : V.map (MulAut.conj x).toMonoidHom ≤ V := by
        rintro _ ⟨v, hv, rfl⟩
        exact hVN x hx v hv
      have h1 : (⁅V, V⁆).map (MulAut.conj x).toMonoidHom ≤ ⁅V, V⁆ := by
        rw [Subgroup.map_commutator]
        exact Subgroup.commutator_mono hm hm
      exact h1 ⟨y, hy, rfl⟩
    intro x hx y hy
    have h1 : ⁅x, y⁆ ∈ ⁅V, V⁆ := Subgroup.commutator_mem_commutator hx hy
    rw [hb, Subgroup.mem_bot] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  have hcard : Nat.card V ≠ 1 := fun h => hVne (Subgroup.card_eq_one.mp h)
  obtain ⟨p, hp, hpV⟩ := Nat.exists_prime_and_dvd hcard
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨V, p, hVH, hVne, hVN, hp, hcomm, ?_, hpV, hmin⟩
  let W : Subgroup G :=
    { carrier := {x | x ∈ V ∧ x ^ p = 1}
      one_mem' := ⟨one_mem _, one_pow _⟩
      mul_mem' := by
        rintro x y ⟨hx, hx1⟩ ⟨hy, hy1⟩
        exact ⟨mul_mem hx hy, by rw [(show Commute x y from hcomm x hx y hy).mul_pow, hx1, hy1, one_mul]⟩
      inv_mem' := by
        rintro x ⟨hx, hx1⟩
        exact ⟨inv_mem hx, by rw [inv_pow, hx1, inv_one]⟩ }
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := V) p hpV
  have hWV : W = V := by
    refine hmin W (fun x hx => hx.1) (ne_bot_of (t := (x : G)) ⟨x.2, ?_⟩ ?_) ?_
    · rw [← hx]; exact congrArg Subtype.val (pow_orderOf_eq_one x)
    · intro h
      have : x = 1 := Subtype.ext h
      rw [this, orderOf_one] at hx
      exact hp.one_lt.ne hx
    · rintro x hx y ⟨hy, hy1⟩
      exact ⟨hVN x hx y hy, by rw [conj_pow, hy1, mul_one, mul_inv_cancel]⟩
  intro y hy
  exact (hWV.symm ▸ hy : y ∈ W).2

lemma extract [Finite G] [Group.IsSolvable G] : ∀ (n : ℕ) (H : Subgroup G), Nat.card H = n →
    (∀ L ≤ H, (Nat.card L).primeFactors = (Nat.card H).primeFactors → L = H) →
    ∃ (lev : ℕ → ℕ) (Q : ℕ → Subgroup G), Tower (Nat.card H).primeFactors lev Q ∧
      (⨆ p ∈ (Nat.card H).primeFactors, Q p) = H := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro H hHn hHm
  by_cases hH : H = ⊥
  · subst hH
    refine ⟨fun _ => 0, fun _ => ⊥, ?_, by simp⟩
    rw [Subgroup.card_bot, Nat.primeFactors_one]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨V, p, hVH, hVne, hVN, hp, hVc, hVp, hpV, hVmin⟩ := minV H hH
  obtain ⟨K0, hK1, hK2⟩ := exists_hall_subgroup (· ≠ p) _ H rfl inferInstance
  let K : Subgroup G := K0.map H.subtype
  have hKH : K ≤ H := Subgroup.map_subtype_le _
  have hKc : Nat.card K = Nat.card K0 := Subgroup.card_map_of_injective H.subtype_injective
  have hpK : p ∉ (Nat.card K).primeFactors := fun h => hK1 p (hKc ▸ h) rfl
  have hpK' : ¬ p ∣ Nat.card K := fun h => hpK (Nat.mem_primeFactors.mpr ⟨hp, h, Nat.card_pos.ne'⟩)
  have hrK : ∀ r ∈ (Nat.card H).primeFactors, r ≠ p → r ∈ (Nat.card K).primeFactors := by
    intro r hr hrp
    have hr' := Nat.mem_primeFactors.mp hr
    have h1 : r ∣ Nat.card K0 * K0.index := by rw [Subgroup.card_mul_index]; exact hr'.2.1
    rcases (Nat.Prime.dvd_mul hr'.1).mp h1 with h | h
    · exact Nat.mem_primeFactors.mpr ⟨hr'.1, hKc ▸ h, Nat.card_pos.ne'⟩
    · exact (hK2 r (Nat.mem_primeFactors.mpr ⟨hr'.1, h, Subgroup.index_ne_zero_of_finite⟩) hrp).elim
  have hpH : p ∈ (Nat.card H).primeFactors := pf_mono hVH
    (Nat.mem_primeFactors.mpr ⟨hp, hpV, Nat.card_pos.ne'⟩)
  have hpi : (Nat.card H).primeFactors = insert p (Nat.card K).primeFactors := by
    ext r
    rw [Finset.mem_insert]
    constructor
    · intro h
      by_cases hrp : r = p
      · exact Or.inl hrp
      · exact Or.inr (hrK r h hrp)
    · rintro (rfl | h)
      · exact hpH
      · exact pf_mono hKH h
  have hfull : ∀ L ≤ K, (Nat.card L).primeFactors = (Nat.card K).primeFactors → L ⊔ V = H := by
    intro L hL hLp
    refine hHm _ (sup_le (hL.trans hKH) hVH) (subset_antisymm (pf_mono (sup_le (hL.trans hKH) hVH)) ?_)
    rw [hpi]
    refine Finset.insert_subset (pf_mono (le_sup_right (a := L))
      (Nat.mem_primeFactors.mpr ⟨hp, hpV, Nat.card_pos.ne'⟩)) ?_
    rw [← hLp]
    exact pf_mono le_sup_left
  have hKV : K ⊔ V = H := hfull K le_rfl rfl
  have hKmin : ∀ L ≤ K, (Nat.card L).primeFactors = (Nat.card K).primeFactors → L = K := by
    intro L hL hLp
    refine le_antisymm hL fun x hx => ?_
    obtain ⟨l, hl, v, hv, hxl⟩ := mem_prod (hVN.mono (hL.trans hKH)) (hfull L hL hLp ▸ hKH hx : x ∈ L ⊔ V)
    have hvK : v ∈ K := by
      have : v = l⁻¹ * x := by rw [hxl]; group
      rw [this]; exact mul_mem (inv_mem (hL hl)) hx
    have h1 : v ^ Nat.card K = 1 := by
      have := pow_card_eq_one' (x := (⟨v, hvK⟩ : K))
      exact congrArg Subtype.val this
    have h2 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hVp v hv)) (orderOf_dvd_of_pow_eq_one h1)
    rw [((Nat.Prime.coprime_iff_not_dvd hp).mpr hpK').gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h2
    rw [hxl, h2, mul_one]; exact hl
  have hKlt : Nat.card K < n := by
    rw [← hHn]
    refine lt_of_le_of_ne (Subgroup.card_le_of_le hKH) fun h => hpK ?_
    rw [h]; exact hpH
  obtain ⟨lev, Q, T, hsup⟩ := ih _ hKlt K rfl hKmin
  set S := (Nat.card K).primeFactors with hS
  have hQK : ∀ r ∈ S, Q r ≤ K := fun r hr => by
    rw [← hsup]; exact le_iSup₂_of_le r hr le_rfl
  have hQV : ∀ r ∈ S, Nrm (Q r) V := fun r hr => hVN.mono ((hQK r hr).trans hKH)
  let B := S.filter (fun r => ¬ Com (Q r) V)
  let l := B.sup (fun r => lev r + 1)
  have hl : ∀ r ∈ S, l ≤ lev r → Com (Q r) V := by
    intro r hr h
    by_contra hc
    have := Finset.le_sup (f := fun r => lev r + 1) (Finset.mem_filter.mpr ⟨hr, hc⟩ : r ∈ B)
    have : lev r + 1 ≤ l := this
    omega
  let lev2 : ℕ → ℕ := fun r => if r = p then l else lev r
  let Q2 : ℕ → Subgroup G := fun r => if r = p then V else Q r
  have hl2p : lev2 p = l := if_pos rfl
  have hQ2p : Q2 p = V := if_pos rfl
  have hl2 : ∀ r ∈ S, lev2 r = lev r := fun r hr => if_neg (by rintro rfl; exact hpK hr)
  have hQ2 : ∀ r ∈ S, Q2 r = Q r := fun r hr => if_neg (by rintro rfl; exact hpK hr)
  refine ⟨lev2, Q2, ?_, ?_⟩
  · rw [hpi]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with h | h
      · rw [h]; exact hp
      · exact T.prime r h
    · intro r hr
      rcases Finset.mem_insert.mp hr with h | h
      · rw [h, hQ2p]; exact hVne
      · rw [hQ2 r h]; exact T.ne r h
    · intro r hr
      rcases Finset.mem_insert.mp hr with h | h
      · rw [h, hQ2p]; exact hVp
      · rw [hQ2 r h]; exact T.exp r h
    · intro a ha b hb hlt
      rcases Finset.mem_insert.mp ha with h | h <;> rcases Finset.mem_insert.mp hb with h' | h'
      · rw [h, h'] at hlt; exact (lt_irrefl _ hlt).elim
      · rw [h, hl2p, hl2 b h'] at hlt
        rw [h, hQ2p, hQ2 b h']; exact (hl b h' hlt.le).symm.nrm
      · rw [h', hQ2p, hQ2 a h]; exact hQV a h
      · rw [hl2 a h, hl2 b h'] at hlt
        rw [hQ2 a h, hQ2 b h']; exact T.nrm a h b h' hlt
    · intro a ha b hb he
      rcases Finset.mem_insert.mp ha with h | h <;> rcases Finset.mem_insert.mp hb with h' | h'
      · rw [h, h', hQ2p]; exact hVc
      · rw [h, hl2p, hl2 b h'] at he
        rw [h, hQ2p, hQ2 b h']; exact (hl b h' he.le).symm
      · rw [h', hl2p, hl2 a h] at he
        rw [h', hQ2p, hQ2 a h]; exact hl a h he.ge
      · rw [hl2 a h, hl2 b h'] at he
        rw [hQ2 a h, hQ2 b h']; exact T.same a h b h' he
    · intro b hb W hW hWN
      rcases Finset.mem_insert.mp hb with h | h
      · rw [h, hQ2p] at hW ⊢
        by_cases hWb : W = ⊥
        · exact Or.inl hWb
        · refine Or.inr (hVmin W hW hWb (nrm_le.mpr ?_))
          rw [← hKV, ← hsup]
          refine sup_le (iSup₂_le fun r hr => nrm_le.mp ?_) (nrm_le.mp (hVc.mono le_rfl hW).nrm)
          by_cases hrl : lev r < l
          · have := hWN r (Finset.mem_insert_of_mem hr) (by rw [h, hl2p, hl2 r hr]; exact hrl)
            rwa [hQ2 r hr] at this
          · exact ((hl r hr (not_lt.mp hrl)).mono le_rfl hW).nrm
      · rw [hQ2 b h] at hW ⊢
        refine T.irr b h W hW fun a ha hlt => ?_
        have := hWN a (Finset.mem_insert_of_mem ha) (by rw [hl2 a ha, hl2 b h]; exact hlt)
        rwa [hQ2 a ha] at this
    · intro b hb hne
      rcases Finset.mem_insert.mp hb with h | h
      · rw [h, hl2p] at hne
        rw [h, hl2p, hQ2p]
        have hBne : B.Nonempty := by
          by_contra hB
          rw [Finset.not_nonempty_iff_eq_empty] at hB
          apply hne
          simp only [l, hB, Finset.sup_empty, bot_eq_zero']
        obtain ⟨r, hr, hrl⟩ := Finset.exists_mem_eq_sup B hBne (fun r => lev r + 1)
        obtain ⟨hrS, hrc⟩ := Finset.mem_filter.mp hr
        exact ⟨r, Finset.mem_insert_of_mem hrS, by rw [hl2 r hrS]; exact hrl.symm, by rwa [hQ2 r hrS]⟩
      · rw [hl2 b h] at hne
        obtain ⟨r, hr, hrl, hrc⟩ := T.act b h hne
        exact ⟨r, Finset.mem_insert_of_mem hr, by rw [hl2 r hr, hl2 b h]; exact hrl,
          by rwa [hQ2 r hr, hQ2 b h]⟩
  · rw [hpi]
    apply le_antisymm
    · refine iSup₂_le fun r hr => ?_
      rcases Finset.mem_insert.mp hr with h | h
      · rw [h, hQ2p]; exact hVH
      · rw [hQ2 r h]; exact (hQK r h).trans hKH
    · rw [← hKV]
      refine sup_le ?_ (le_iSup₂_of_le p (Finset.mem_insert_self _ _) hQ2p.ge)
      rw [← hsup]
      exact iSup₂_le fun r hr => le_iSup₂_of_le r (Finset.mem_insert_of_mem hr) (hQ2 r hr).ge

end OMA.P_mo_275054_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_275054_R1_H3_R1_H1_R1.H3 := by
  refine ⟨4, ?_⟩
  intro G _ _ hsol hmin hbig m hm
  haveI := hsol
  have htop : Nat.card (⊤ : Subgroup G) = Nat.card G := Subgroup.card_top
  obtain ⟨lev, Q, T, -⟩ := OMA.P_mo_275054_R1_H3_R1_H1_R1_H3.extract (G := G) _ ⊤ rfl
    (fun L _ hL => hmin L (by rw [hL, htop]))
  rw [htop] at T
  exact (Finset.card_le_card (Nat.primeFactors_mono (Subgroup.card_subgroup_dvd_card _)
    Nat.card_pos.ne')).trans (OMA.P_mo_275054_R1_H3_R1_H1_R1_H3.tower_bound T hbig hm)
