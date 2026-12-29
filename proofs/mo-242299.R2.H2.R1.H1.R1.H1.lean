import OMAReductions.R_mo_242299_R2_H2_R1_H1_R1

/-!
# Subgroup intervals in the small simple case

Source: https://mathoverflow.net/questions/242299
The question credits Alexander Hulpke for computations up to index 47.
Here we check a cyclic witness directly for every nontrivial subgroup
of A5. First use the classification up to order 100 from the argument
credited below. For A5 use the 60 even permutations of 0,...,4, in
lexicographic order. Each multiplication row has 60 six-bit fields.

The certificate splits on inclusion of a point, forces inclusion of
products, and checks either a contradiction or a completed mask at
every leaf. Only coverage of the subgroups is needed. The table bounds
the number of possible supersets by the number of divisors of the
index. Distinct divisors give distinct power kernels in a cyclic group.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383380 (via LTS Wiki)
-- Credit: @para1lel for the small simple group and A5 lemmas below.
namespace Erdos1160SimpleGroupsLe300

open Subgroup Equiv

-- ============================================================================
-- Section 1: Core finite simple group lemmas
-- ============================================================================

private lemma action_injective_of_ne_top {S : Type*} [Group S] [IsSimpleGroup S]
    {M : Subgroup S} (hM : M ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ M)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have hnorm : (MulAction.toPermHom S (S ⧸ M)).ker.Normal := MonoidHom.normal_ker _
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · exact hbot
  · exfalso
    apply hM
    rw [eq_top_iff]
    intro g _
    have hg : g ∈ (MulAction.toPermHom S (S ⧸ M)).ker := by rw [htop]; trivial
    rw [MonoidHom.mem_ker] at hg
    have h1 : (MulAction.toPermHom S (S ⧸ M) g) (QuotientGroup.mk (1 : S) : S ⧸ M) =
        (QuotientGroup.mk (1 : S) : S ⧸ M) := by
      rw [hg]; rfl
    change (QuotientGroup.mk (g * 1 : S) : S ⧸ M) = QuotientGroup.mk (1 : S) at h1
    rw [mul_one, QuotientGroup.eq] at h1
    simpa using M.inv_mem h1

private lemma two_lt_card_of_nonabelian {S : Type*} [Group S] [Finite S]
    (hnc : ¬ IsMulCommutative S) : 2 < Nat.card S := by
  by_contra hle
  push Not at hle
  have hpos : 0 < Nat.card S := Nat.card_pos
  interval_cases h : Nat.card S
  · have : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hnc ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have hc : IsCyclic S := isCyclic_of_prime_card h
    exact hnc inferInstance

private lemma card_alternatingGroup_fin (n : ℕ) (hn : 2 ≤ n) :
    2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Perm (Fin n) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, Equiv.Perm.sign_swap ?_⟩
      intro heq
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
      exact absurd h01 (by decide)
  have heq : alternatingGroup (Fin n) = Equiv.Perm.sign.ker := rfl
  have hidx : (alternatingGroup (Fin n)).index = 2 := by
    rw [Subgroup.index_eq_card, heq]
    have hq : Nat.card (Perm (Fin n) ⧸ (Equiv.Perm.sign : Perm (Fin n) →* ℤˣ).ker) = Nat.card ℤˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
    rw [hq, Nat.card_eq_fintype_card]
    decide
  have hmul := (alternatingGroup (Fin n)).card_mul_index
  have hperm : Nat.card (Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hidx, hperm] at hmul
  linarith

private lemma embed_alternatingGroup_of_index {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {M : Subgroup S} {k : ℕ} (hidx : M.index = k) (hk : 2 ≤ k) :
    ∃ ψ : S →* alternatingGroup (Fin k), Function.Injective ψ := by
  have hMne : M ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hidx; omega
  have hinj := action_injective_of_ne_top hMne
  have hqcard : Nat.card (S ⧸ M) = k := by rw [← Subgroup.index_eq_card, hidx]
  let _ : Fintype (S ⧸ M) := Fintype.ofFinite (S ⧸ M)
  obtain ⟨e⟩ : Nonempty (S ⧸ M ≃ Fin k) :=
    Fintype.card_eq.mp (by rw [← Nat.card_eq_fintype_card, hqcard, Fintype.card_fin])
  let congrHom : Perm (S ⧸ M) →* Perm (Fin k) :=
    { toFun := e.permCongr
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp }
  let ψ : S →* Perm (Fin k) := congrHom.comp (MulAction.toPermHom S (S ⧸ M))
  have hψinj : Function.Injective ψ := e.permCongr.injective.comp hinj
  have hsign : ∀ s : S, Equiv.Perm.sign (ψ s) = 1 := by
    let f : S →* ℤˣ := Equiv.Perm.sign.comp ψ
    have hnorm : f.ker.Normal := MonoidHom.normal_ker f
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
    · exfalso
      have hfinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hbot
      have hle : Nat.card S ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective f hfinj
      have hz2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      have hgt := two_lt_card_of_nonabelian hnc
      omega
    · intro s
      have hs : s ∈ f.ker := by rw [htop]; trivial
      exact MonoidHom.mem_ker.mp hs
  refine ⟨ψ.codRestrict (alternatingGroup (Fin k))
    (fun s => Equiv.Perm.mem_alternatingGroup.mpr (hsign s)), ?_⟩
  intro a b hab
  exact hψinj (congrArg Subtype.val hab)

private lemma card_range_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : Nat.card f.range = Nat.card G :=
  Nat.card_congr
    (Equiv.ofBijective (fun g : G => (⟨f g, ⟨g, rfl⟩⟩ : f.range))
      ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩).symm

private lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {M : Subgroup S} (hM : M ≠ ⊤) :
    2 * Nat.card S ∣ M.index.factorial := by
  have hk : 2 ≤ M.index := by
    have hpos : 0 < M.index := by
      have hm := M.card_mul_index
      have hS : 0 < Nat.card S := Nat.card_pos
      have hMpos : 0 < Nat.card M := Nat.card_pos
      nlinarith
    have hne1 : M.index ≠ 1 := fun h1 => hM (Subgroup.index_eq_one.mp h1)
    omega
  obtain ⟨ψ, hψinj⟩ := embed_alternatingGroup_of_index hnc rfl hk
  have hdvd : Nat.card S ∣ Nat.card (alternatingGroup (Fin M.index)) := by
    have hrange : Nat.card ψ.range = Nat.card S :=
      card_range_of_injective ψ hψinj
    rw [← hrange]
    exact Subgroup.card_subgroup_dvd_card _
  rw [← card_alternatingGroup_fin M.index hk]
  exact mul_dvd_mul_left 2 hdvd

private lemma not_prime_power_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p k : ℕ} (hp : p.Prime) : Nat.card S ≠ p ^ k := by
  intro hcard
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p S := IsPGroup.of_card hcard
  have hgt2 := two_lt_card_of_nonabelian hnc
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hzc : Nontrivial (Subgroup.center S) := hpg.center_nontrivial
  have hz_ne : Subgroup.center S ≠ ⊥ := by
    intro hbot
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hzc
    rw [hbot, Subgroup.mem_bot] at ha hb
    exact hab (Subtype.ext (ha.trans hb.symm))
  have hz_norm : (Subgroup.center S).Normal := inferInstance
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hz_norm with hbot | htop
  · exact hz_ne hbot
  · apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center S := by rw [htop]; trivial
    exact (Subgroup.mem_center_iff.mp ha b).symm

private lemma one_lt_card_sylow_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime] (hdvd : p ∣ Nat.card S) :
    1 < Nat.card (Sylow p S) := by
  by_contra hle
  push Not at hle
  have : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp hle
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hnorm : (P : Subgroup S).Normal := P.normal_of_subsingleton
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · have hPcard := P.card_eq_multiplicity
    rw [hbot, Subgroup.card_bot] at hPcard
    have hge : 1 ≤ (Nat.card S).factorization p :=
      (Fact.out : p.Prime).dvd_iff_one_le_factorization Nat.card_pos.ne' |>.mp hdvd
    have hpow : p ≤ p ^ (Nat.card S).factorization p :=
      Nat.le_self_pow (by omega) p
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  · have hPcard := P.card_eq_multiplicity
    rw [htop, Subgroup.card_top] at hPcard
    exact not_prime_power_of_simple hnc Fact.out hPcard

private lemma not_normalizer_le_centralizer_of_simple {S : Type*} [Group S] [Finite S]
    [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime]
    (hdvd : p ∣ Nat.card S) (P : Sylow p S) :
    ¬ (Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) := by
  intro hle
  have hcomp := MonoidHom.ker_transferSylow_isComplement' P hle
  have hnorm : (MonoidHom.transferSylow P hle).ker.Normal := MonoidHom.normal_ker _
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · have hPtop : (P : Subgroup S) = ⊤ := by
      rw [hbot] at hcomp
      exact Subgroup.isComplement'_bot_left.mp hcomp
    have hPcard := P.card_eq_multiplicity
    rw [hPtop, Subgroup.card_top] at hPcard
    exact not_prime_power_of_simple hnc Fact.out hPcard
  · have hPbot : (P : Subgroup S) = ⊥ := by
      rw [htop] at hcomp
      exact Subgroup.isComplement'_top_left.mp hcomp
    have hPcard := P.card_eq_multiplicity
    rw [hPbot, Subgroup.card_bot] at hPcard
    have hge : 1 ≤ (Nat.card S).factorization p :=
      (Fact.out : p.Prime).dvd_iff_one_le_factorization Nat.card_pos.ne' |>.mp hdvd
    have hpow : p ≤ p ^ (Nat.card S).factorization p := Nat.le_self_pow (by omega) p
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega

private lemma minFac_sq_dvd_card_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) : ((Nat.card S).minFac) ^ 2 ∣ Nat.card S := by
  have hgt2 := two_lt_card_of_nonabelian hnc
  set p := (Nat.card S).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd (Nat.card S)
  by_contra hnsq
  have hfac1 : (Nat.card S).factorization p = 1 := by
    have hge : 1 ≤ (Nat.card S).factorization p :=
      (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hp_dvd
    have hlt : ¬ 2 ≤ (Nat.card S).factorization p := fun h2 =>
      hnsq ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h2)
    omega
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hPcard : Nat.card P = p := by rw [P.card_eq_multiplicity, hfac1, pow_one]
  have hcyc : IsCyclic P := isCyclic_of_prime_card hPcard
  exact not_normalizer_le_centralizer_of_simple hnc hp_dvd P
    (hcyc.normalizer_le_centralizer hp_def.symm)

private lemma sylow_count_spec {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime] (hdvd : p ∣ Nat.card S) :
    let n := Nat.card (Sylow p S)
    1 < n ∧ n ∣ (Nat.card S / p ^ (Nat.card S).factorization p) ∧
    n % p = 1 ∧ 2 * Nat.card S ∣ n.factorial := by
  dsimp only
  have hgt1 := one_lt_card_sylow_of_simple hnc hdvd
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hmod : Nat.card (Sylow p S) % p = 1 := by
    have hm := card_sylow_modEq_one p S
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at hm
    exact hm
  have hidx_dvd : Nat.card (Sylow p S) ∣ (Nat.card S / p ^ (Nat.card S).factorization p) := by
    have h1 := Sylow.card_dvd_index P
    have h2 := (P : Subgroup S).card_mul_index
    rw [P.card_eq_multiplicity] at h2
    have hpow_pos : 0 < p ^ (Nat.card S).factorization p :=
      pow_pos (Fact.out : p.Prime).pos _
    have hidx_eq : (P : Subgroup S).index = Nat.card S / p ^ (Nat.card S).factorization p := by
      have hmul := Nat.mul_div_cancel_left (P : Subgroup S).index hpow_pos
      rw [h2] at hmul
      exact hmul.symm
    rwa [hidx_eq] at h1
  have hfac_dvd : 2 * Nat.card S ∣ (Nat.card (Sylow p S)).factorial := by
    have heq : Nat.card (Sylow p S) = (Subgroup.normalizer (P : Set S)).index :=
      Sylow.card_eq_index_normalizer P
    have hne : Subgroup.normalizer (P : Set S) ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.index_top] at heq
      omega
    rw [heq]
    exact two_mul_card_dvd_index_factorial hnc hne
  exact ⟨hgt1, hidx_dvd, hmod, hfac_dvd⟩

-- ============================================================================
-- Section 2: Computable arithmetic sieve for s ≤ 300
-- ============================================================================

private def powValAux (fuel n p : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | k + 1 =>
    if p ≤ 1 ∨ n = 0 then 0
    else if n % p = 0 then 1 + powValAux k (n / p) p else 0

private def powVal (n p : ℕ) : ℕ := powValAux 10 n p

private lemma powValAux_eq_factorization :
    ∀ (fuel n p : ℕ), p.Prime → n ≠ 0 → n.factorization p ≤ fuel →
      powValAux fuel n p = n.factorization p
  | 0, n, p, hp, hn, hle => by
    simp only [powValAux]
    omega
  | k + 1, n, p, hp, hn, hle => by
    simp only [powValAux]
    have hcond : ¬ (p ≤ 1 ∨ n = 0) := by have := hp.two_le; omega
    rw [if_neg hcond]
    by_cases hd : n % p = 0
    · rw [if_pos hd]
      have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      have hdiv_ne : n / p ≠ 0 := by
        intro h0; have := Nat.eq_mul_of_div_eq_left hpdvd h0; omega
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
      have hfac_eq : n.factorization p = 1 + (n / p).factorization p := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul hp.ne_zero hdiv_ne, Finsupp.add_apply, hp.factorization_self]
      rw [hfac_eq, powValAux_eq_factorization k (n / p) p hp hdiv_ne (by omega)]
    · rw [if_neg hd]
      have hndvd : ¬ p ∣ n := fun h => hd (Nat.mod_eq_zero_of_dvd h)
      exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm

private lemma pow_powVal_eq_factorization (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hle : n ≤ 300) :
    powVal n p = n.factorization p := by
  apply powValAux_eq_factorization 10 n p hp hn
  by_contra hgt
  push Not at hgt
  have h11 : 11 ≤ n.factorization p := by omega
  have hdvd : p ^ 11 ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr h11
  have hle1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have h2 : 2 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp.two_le 11
  have h2048 : 2 ^ 11 = 2048 := by decide
  omega

private lemma factorization_eq_of_powVal {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hle : n ≤ 300)
    (hk : powVal n p = k) : n.factorization p = k :=
  (pow_powVal_eq_factorization n p hp hn hle).symm.trans hk

private def factMod (c d : ℕ) : ℕ :=
  match c with
  | 0 => 1 % d
  | k + 1 => ((k + 1) * factMod k d) % d

private lemma factMod_eq (c d : ℕ) : factMod c d = c.factorial % d := by
  induction c with
  | zero => rfl
  | succ k ih =>
    simp only [factMod, Nat.factorial_succ, ih, Nat.mul_mod_mod]

private def primeOk (n p : ℕ) : Bool :=
  let m := n / p ^ powVal n p
  (List.range (m + 1)).any fun c =>
    (1 < c) && (m % c == 0) && (c % p == 1) && (factMod c (2 * n) == 0)

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def isCandOrder (n : ℕ) : Bool :=
  (4 ≤ n) &&
  (n % (n.minFac * n.minFac) == 0) &&
  (n != n.minFac ^ powVal n n.minFac) &&
  smallPrimes.all fun p =>
    if n % p == 0 then primeOk n p else true

private def allowedOrders : List ℕ :=
  [56, 60, 120, 132, 144, 168, 180, 240, 252, 264, 280, 288]

private lemma candOrders_le_300 :
    ∀ n : Fin 301, isCandOrder n.val = true → n.val ∈ allowedOrders := by
  decide +kernel

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private lemma simple_card_mem_allowed {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hle : Nat.card S ≤ 300) :
    Nat.card S ∈ allowedOrders := by
  have hgt2 := two_lt_card_of_nonabelian hnc
  have hge4 : 4 ≤ Nat.card S := by
    by_contra hlt
    have h3 : Nat.card S = 3 := by omega
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hc : IsCyclic S := isCyclic_of_prime_card h3
    exact hnc inferInstance
  have hcand : isCandOrder (Nat.card S) = true := by
    unfold isCandOrder
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨⟨hge4, ?_⟩, ?_⟩, ?_⟩
    · have hsq := minFac_sq_dvd_card_of_simple hnc
      rw [sq] at hsq
      exact Nat.mod_eq_zero_of_dvd hsq
    · exact not_prime_power_of_simple hnc (Nat.minFac_prime (by omega))
    · intro p hp_mem
      have hprime : p.Prime := smallPrimes_prime p hp_mem
      split_ifs with hpdvd0
      · have hpdvd : p ∣ Nat.card S := Nat.dvd_of_mod_eq_zero hpdvd0
        have : Fact p.Prime := ⟨hprime⟩
        obtain ⟨hgt1, hmdvd, hmod, hfac⟩ := sylow_count_spec hnc hpdvd
        unfold primeOk
        rw [List.any_eq_true]
        rw [pow_powVal_eq_factorization (Nat.card S) p hprime Nat.card_pos.ne' hle]
        refine ⟨Nat.card (Sylow p S), ?_, ?_⟩
        · rw [List.mem_range]
          have hmpos : 0 < Nat.card S / p ^ (Nat.card S).factorization p :=
            Nat.div_pos (Nat.le_of_dvd Nat.card_pos (Nat.ordProj_dvd _ _)) (pow_pos hprime.pos _)
          have hcle := Nat.le_of_dvd hmpos hmdvd
          omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨⟨hgt1, Nat.mod_eq_zero_of_dvd hmdvd⟩, hmod⟩, by
            rw [factMod_eq]; exact Nat.mod_eq_zero_of_dvd hfac⟩
      · rfl
  exact candOrders_le_300 ⟨Nat.card S, by omega⟩ hcand

private lemma card_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    Nat.card H < Nat.card K := by
  have hle := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h.le)
  by_contra hge
  exact h.ne (Subgroup.eq_of_le_of_card_ge h.le (by omega))

-- ============================================================================
-- Section 3: Reusable counting & Sylow intersection lemmas
-- ============================================================================

private lemma card_sUnion_sylow_disjoint {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p q : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = q)
    (hdisj : ∀ P Q : Sylow p G, P ≠ Q → (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥) :
    (Finset.univ.biUnion fun P : Sylow p G =>
      @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card =
      Nat.card (Sylow p G) * (q - 1) := by
  classical
  rw [Finset.card_biUnion]
  · have hsum : (∑ P : Sylow p G,
        (@Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card) =
        ∑ _P : Sylow p G, (q - 1) := by
      apply Finset.sum_congr rfl
      intro P _
      let sP : Finset G := @Finset.filter G (fun g => g ∈ (P : Subgroup G)) (Classical.decPred _) Finset.univ
      have hP : sP.card = q := by
        have := hcard P
        rw [Nat.card_eq_fintype_card] at this
        simpa [sP, Fintype.card_subtype] using this
      have h1 : (1 : G) ∈ sP := by simp [sP]
      have hsplit : @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ =
          sP.erase 1 := by
        ext g; simp [sP, and_comm]
      rw [hsplit, Finset.card_erase_of_mem h1, hP]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  · intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hgP hgQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgP hgQ
    have hmem : g ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := ⟨hgP.1, hgQ.1⟩
    rw [hdisj P Q hPQ, Subgroup.mem_bot] at hmem
    exact hgP.2 hmem

private lemma sylow_prime_disjoint {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = p)
    (P Q : Sylow p G) (hPQ : P ≠ Q) : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
  by_contra hne
  let I : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G)
  have hd : Nat.card I ∣ p := by
    rw [← hcard P]; exact Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime Fact.out).mp hd with h1 | hp
  · exact hne ((Subgroup.card_eq_one).mp h1)
  · have hPeq : I = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp, hcard P])
    have hQeq : I = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp, hcard Q])
    apply hPQ
    ext x
    have heq : (P : Subgroup G) = (Q : Subgroup G) := hPeq.symm.trans hQeq
    simp [heq]

private lemma card_sUnion_sylow_prime {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = p) :
    (Finset.univ.biUnion fun P : Sylow p G =>
      @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card =
      Nat.card (Sylow p G) * (p - 1) :=
  card_sUnion_sylow_disjoint hcard (sylow_prime_disjoint hcard)

private lemma sylow_card_of_pow {G : Type*} [Group G] [Finite G] {p k : ℕ} [Fact p.Prime]
    (h1 : p ^ k ∣ Nat.card G) (h2 : ¬ p ^ (k + 1) ∣ Nat.card G) (P : Sylow p G) :
    Nat.card P = p ^ k := by
  have hp : p.Prime := Fact.out
  have hge : k ≤ (Nat.card G).factorization p :=
    (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp h1
  have hlt : ¬ k + 1 ≤ (Nat.card G).factorization p := fun h =>
    h2 ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h)
  have heq : (Nat.card G).factorization p = k := by omega
  rw [P.card_eq_multiplicity, heq]

private lemma card_subgroupOf_eq {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma card_sup_ge_of_inf {G : Type*} [Group G] [Finite G] (A B : Subgroup G) :
    Nat.card A * Nat.card B ≤ Nat.card (A ⊓ B : Subgroup G) * Nat.card (A ⊔ B : Subgroup G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let f : A × B → G := fun x => x.1.1 * x.2.1
  have hfib : ∀ y ∈ Finset.image f Finset.univ,
      (Finset.univ.filter fun x : A × B => f x = y).card ≤ Nat.card (A ⊓ B : Subgroup G) := by
    intro y hy
    obtain ⟨⟨a0, b0⟩, _, rfl⟩ := Finset.mem_image.mp hy
    let g : {x : A × B // f x = a0.1 * b0.1} → (A ⊓ B : Subgroup G) := fun x =>
      ⟨a0.1⁻¹ * x.1.1.1, by
        have hrel : a0.1⁻¹ * x.1.1.1 = b0.1 * x.1.2.1⁻¹ := by
          have hx : x.1.1.1 * x.1.2.1 = a0.1 * b0.1 := x.2
          calc a0.1⁻¹ * x.1.1.1 = a0.1⁻¹ * (x.1.1.1 * x.1.2.1) * x.1.2.1⁻¹ := by group
            _ = a0.1⁻¹ * (a0.1 * b0.1) * x.1.2.1⁻¹ := by rw [hx]
            _ = b0.1 * x.1.2.1⁻¹ := by group
        refine ⟨A.mul_mem (A.inv_mem a0.2) x.1.1.2, ?_⟩
        rw [hrel]
        exact B.mul_mem b0.2 (B.inv_mem x.1.2.2)⟩
    have hginj : Function.Injective g := by
      intro ⟨⟨a1, b1⟩, h1⟩ ⟨⟨a2, b2⟩, h2⟩ heq
      have ha : a1.1 = a2.1 := by
        have := congrArg Subtype.val heq
        dsimp only [g] at this
        exact mul_left_cancel this
      have hb : b1.1 = b2.1 := by
        dsimp only [f] at h1 h2
        have hmul : a1.1 * b1.1 = a1.1 * b2.1 := by rw [h1, ← h2, ha]
        exact mul_left_cancel hmul
      exact Subtype.ext (Prod.ext (Subtype.ext ha) (Subtype.ext hb))
    have hcard_le := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hcard_le
    exact hcard_le
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (A × B))) (t := Finset.image f Finset.univ) (f := f)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have h1 : Nat.card A * Nat.card B ≤
      Nat.card (A ⊓ B : Subgroup G) * (Finset.image f Finset.univ).card := by
    have hle : (Finset.univ : Finset (A × B)).card ≤
        ∑ _y ∈ Finset.image f Finset.univ, Nat.card (A ⊓ B : Subgroup G) := by
      rw [hsum]
      exact Finset.sum_le_sum hfib
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
    linarith
  have hsub : (Finset.image f Finset.univ).card ≤ Nat.card (A ⊔ B : Subgroup G) := by
    have hmem : ∀ y ∈ Finset.image f Finset.univ,
        y ∈ (Finset.univ.filter fun g : G => g ∈ (A ⊔ B : Subgroup G)) := by
      intro y hy
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha : A ≤ A ⊔ B := le_sup_left
      have hb : B ≤ A ⊔ B := le_sup_right
      exact (A ⊔ B).mul_mem (ha a.2) (hb b.2)
    calc (Finset.image f Finset.univ).card
        ≤ (Finset.univ.filter fun g : G => g ∈ (A ⊔ B : Subgroup G)).card :=
          Finset.card_le_card hmem
      _ = Nat.card (A ⊔ B : Subgroup G) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h1.trans (Nat.mul_le_mul_left _ hsub)

private lemma sylow_p2_inter_normalizer {S : Type*} [Group S] [Finite S]
    {p : ℕ} [Fact p.Prime] {P Q : Sylow p S} (hPQ : P ≠ Q)
    (hPcard : Nat.card P = p ^ 2) (hQcard : Nat.card Q = p ^ 2)
    (hne : (P : Subgroup S) ⊓ (Q : Subgroup S) ≠ ⊥) :
    let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
    Nat.card I = p ∧ p ^ 2 ∣ Nat.card (Subgroup.normalizer (I : Set S)) ∧
    p ^ 3 ≤ Nat.card (Subgroup.normalizer (I : Set S)) ∧
    (P : Subgroup S) ≤ Subgroup.normalizer (I : Set S) ∧
    (Q : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
  dsimp only
  let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
  have hI_card : Nat.card I = p := by
    have hd : Nat.card I ∣ p ^ 2 := by rw [← hPcard]; exact Subgroup.card_dvd_of_le inf_le_left
    rcases (Nat.dvd_prime_pow Fact.out).mp hd with ⟨k, hk, hcardI⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exfalso; rw [pow_zero] at hcardI; exact hne ((Subgroup.card_eq_one).mp hcardI)
    · exact hcardI.trans (pow_one p)
    · exfalso
      have hPeq : I = (P : Subgroup S) :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hcardI, hPcard])
      have hQeq : I = (Q : Subgroup S) :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcardI, hQcard])
      apply hPQ
      ext x
      have heq : (P : Subgroup S) = (Q : Subgroup S) := hPeq.symm.trans hQeq
      simp [heq]
  have hPcomm : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hPcard
  have hQcomm : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQcard
  have hPleN : (P : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have hcomm : ∀ z ∈ (P : Subgroup S), x * z = z * x := fun z hz =>
      congrArg Subtype.val (hPcomm.is_comm.comm ⟨x, hx⟩ ⟨z, hz⟩)
    constructor
    · intro hy
      have : x * y * x⁻¹ = y := by rw [hcomm y hy.1]; group
      rwa [this]
    · intro hy
      have hmemP : y ∈ (P : Subgroup S) := by
        have h1 : x * y * x⁻¹ ∈ (P : Subgroup S) := hy.1
        have h2 := (P : Subgroup S).mul_mem ((P : Subgroup S).mul_mem ((P : Subgroup S).inv_mem hx) h1) hx
        simpa [mul_assoc] using h2
      have : x * y * x⁻¹ = y := by rw [hcomm y hmemP]; group
      rwa [this] at hy
  have hQleN : (Q : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have hcomm : ∀ z ∈ (Q : Subgroup S), x * z = z * x := fun z hz =>
      congrArg Subtype.val (hQcomm.is_comm.comm ⟨x, hx⟩ ⟨z, hz⟩)
    constructor
    · intro hy
      have : x * y * x⁻¹ = y := by rw [hcomm y hy.2]; group
      rwa [this]
    · intro hy
      have hmemQ : y ∈ (Q : Subgroup S) := by
        have h1 : x * y * x⁻¹ ∈ (Q : Subgroup S) := hy.2
        have h2 := (Q : Subgroup S).mul_mem ((Q : Subgroup S).mul_mem ((Q : Subgroup S).inv_mem hx) h1) hx
        simpa [mul_assoc] using h2
      have : x * y * x⁻¹ = y := by rw [hcomm y hmemQ]; group
      rwa [this] at hy
  let H : Subgroup S := (P : Subgroup S) ⊔ (Q : Subgroup S)
  have hsup_le : H ≤ Subgroup.normalizer (I : Set S) := sup_le hPleN hQleN
  have hge := card_sup_ge_of_inf (P : Subgroup S) (Q : Subgroup S)
  change Nat.card (P : Subgroup S) * Nat.card (Q : Subgroup S) ≤ Nat.card I * Nat.card H at hge
  rw [hPcard, hQcard, hI_card] at hge
  have hNge : p ^ 3 ≤ Nat.card (Subgroup.normalizer (I : Set S)) := by
    have hsup_le_N : Nat.card H ≤ Nat.card (Subgroup.normalizer (I : Set S)) :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hsup_le)
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have h3 : p * p ^ 3 = p ^ 2 * p ^ 2 := by ring
    nlinarith
  have hdvd : p ^ 2 ∣ Nat.card (Subgroup.normalizer (I : Set S)) := by
    rw [← hPcard]; exact Subgroup.card_dvd_of_le hPleN
  exact ⟨hI_card, hdvd, hNge, hPleN, hQleN⟩

private lemma disjoint_p_q_elements {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p q a b : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hpcard : ∀ P : Sylow p G, Nat.card P = p ^ a)
    (hqcard : ∀ Q : Sylow q G, Nat.card Q = q ^ b) :
    Disjoint
      (Finset.univ.biUnion fun P : Sylow p G =>
        @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ)
      (Finset.univ.biUnion fun Q : Sylow q G =>
        @Finset.filter G (fun g => g ∈ (Q : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ) := by
  classical
  rw [Finset.disjoint_left]
  intro g hgp hgq
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hgp hgq
  obtain ⟨P, hP, hne⟩ := hgp
  obtain ⟨Q, hQ, _⟩ := hgq
  have hdp : orderOf g ∣ p ^ a := by
    have := orderOf_dvd_natCard (⟨g, hP⟩ : (P : Subgroup G))
    rwa [Subgroup.orderOf_mk, hpcard P] at this
  have hdq : orderOf g ∣ q ^ b := by
    have := orderOf_dvd_natCard (⟨g, hQ⟩ : (Q : Subgroup G))
    rwa [Subgroup.orderOf_mk, hqcard Q] at this
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes Fact.out Fact.out).mpr hpq).pow a b
  have ho1 : orderOf g = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdp hdq)
  exact hne (orderOf_eq_one_iff.mp ho1)

-- ============================================================================
-- Section 4: Eliminating the 10 non-simple candidate orders
-- ============================================================================

private lemma no_simple_56 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 56) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨h7gt, h7dvd, h7mod, _⟩ := sylow_count_spec (p := 7) hnc (by rw [hcard]; decide)
  have h7card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P => by
    simpa using sylow_card_of_pow (p := 7) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 8 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 3) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h7eq : Nat.card (Sylow 7 S) = 8 := by
    have hfac7 : (Nat.card S).factorization 7 = 1 := by
      rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
    rw [hfac7, hcard] at h7dvd
    have hle := Nat.le_of_dvd (by decide) h7dvd
    interval_cases h : Nat.card (Sylow 7 S) <;> simp_all
  let S7 : Finset S := Finset.univ.biUnion fun P : Sylow 7 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  have hc7 : S7.card = 48 := by rw [card_sUnion_sylow_prime h7card, h7eq]
  have h2gt := one_lt_card_sylow_of_simple (p := 2) hnc (by rw [hcard]; decide)
  have h2nontriv : Nontrivial (Sylow 2 S) := Finite.one_lt_card_iff_nontrivial.mp h2gt
  obtain ⟨P, Q, hPQ⟩ := h2nontriv
  have hne : ∃ g : S, g ∈ (Q : Subgroup S) ∧ g ∉ (P : Subgroup S) := by
    by_contra h
    push Not at h
    have hQleP : (Q : Subgroup S) ≤ (P : Subgroup S) := h
    have heq : (Q : Subgroup S) = (P : Subgroup S) :=
      Subgroup.eq_of_le_of_card_ge hQleP (by rw [h2card P, h2card Q])
    exact hPQ (Sylow.ext (by ext x; simp [heq]))
  obtain ⟨g0, hg0Q, hg0nP⟩ := hne
  let sP : Finset S := Finset.univ.filter fun g => g ∈ (P : Subgroup S)
  let sP' : Finset S := insert g0 sP
  have hcP : sP.card = 8 := by
    have := h2card P; rw [Nat.card_eq_fintype_card] at this
    simpa [sP, Fintype.card_subtype] using this
  have hcP' : sP'.card = 9 := by
    rw [Finset.card_insert_of_notMem (by simp [sP, hg0nP]), hcP]
  have hdisj : Disjoint S7 sP' := by
    rw [Finset.disjoint_left]
    intro g hg7 hgP
    simp only [S7, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg7
    obtain ⟨R, hR, hne1⟩ := hg7
    have hd7 : orderOf g ∣ 7 := by
      have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
      rwa [Subgroup.orderOf_mk, h7card R] at this
    have hd8 : orderOf g ∣ 8 := by
      rcases Finset.mem_insert.mp hgP with rfl | hgP'
      · have := orderOf_dvd_natCard (⟨g, hg0Q⟩ : (Q : Subgroup S))
        rwa [Subgroup.orderOf_mk, h2card Q] at this
      · simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and] at hgP'
        have := orderOf_dvd_natCard (⟨g, hgP'⟩ : (P : Subgroup S))
        rwa [Subgroup.orderOf_mk, h2card P] at this
    have ho1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd7 hd8)
    exact hne1 (orderOf_eq_one_iff.mp ho1)
  have hle : (S7 ∪ sP').card ≤ Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hc7, hcP', ← Nat.card_eq_fintype_card, hcard] at hle
  omega
private lemma iso_A5_of_card_60 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 60) :
    Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 4 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 2) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h5card : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P => by
    simpa using sylow_card_of_pow (p := 5) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have hex5 : ∃ M : Subgroup S, M.index = 5 := by
    obtain ⟨h2gt, h2dvd, h2mod, h2fac⟩ := sylow_count_spec (p := 2) hnc (by rw [hcard]; decide)
    have hfac2 : (Nat.card S).factorization 2 = 2 := by
      rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
    rw [hfac2, hcard] at h2dvd; rw [hcard] at h2fac
    have h2cases : Nat.card (Sylow 2 S) = 5 ∨ Nat.card (Sylow 2 S) = 15 := by
      have hle := Nat.le_of_dvd (by decide) h2dvd
      have hc : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 5 ∨ Nat.card (Sylow 2 S) = 15 := by
        interval_cases h : Nat.card (Sylow 2 S) <;> omega
      rcases hc with h3 | h5 | h15
      · rw [h3] at h2fac; exact absurd h2fac (by decide)
      · exact Or.inl h5
      · exact Or.inr h15
    rcases h2cases with h5 | h15
    · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 S))
      exact ⟨Subgroup.normalizer (P : Set S),
        by rw [← Sylow.card_eq_index_normalizer P, h5]⟩
    · by_cases hdisj2 : ∀ P Q : Sylow 2 S, P ≠ Q → (P : Subgroup S) ⊓ (Q : Subgroup S) = ⊥
      · exfalso
        obtain ⟨h5gt, h5dvd, h5mod, _⟩ := sylow_count_spec (p := 5) hnc (by rw [hcard]; decide)
        have hfac5 : (Nat.card S).factorization 5 = 1 := by
          rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
        rw [hfac5, hcard] at h5dvd
        have h5eq : Nat.card (Sylow 5 S) = 6 := by
          have hle := Nat.le_of_dvd (by decide) h5dvd
          interval_cases h : Nat.card (Sylow 5 S) <;> simp_all
        let S2 : Finset S := Finset.univ.biUnion fun P : Sylow 2 S =>
          @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
        let S5 : Finset S := Finset.univ.biUnion fun P : Sylow 5 S =>
          @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
        have hc2 : S2.card = 45 := by rw [card_sUnion_sylow_disjoint h2card hdisj2, h15]
        have hc5 : S5.card = 24 := by rw [card_sUnion_sylow_prime h5card, h5eq]
        have hdisj := disjoint_p_q_elements (p := 2) (q := 5) (a := 2) (b := 1) (by decide)
          (fun P => by rw [h2card P]; rfl) (fun Q => by rw [h5card Q]; rfl)
        have hle : (S2 ∪ S5).card ≤ Fintype.card S := Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj, hc2, hc5, ← Nat.card_eq_fintype_card, hcard] at hle
        omega
      · push Not at hdisj2
        obtain ⟨P, Q, hPQ, hne⟩ := hdisj2
        obtain ⟨hIcard, h4dvd, h8le, _, _⟩ := sylow_p2_inter_normalizer hPQ (h2card P) (h2card Q) hne
        let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
        let N := Subgroup.normalizer (I : Set S)
        have hNdvd : Nat.card N ∣ 60 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
        have hNne : N ≠ ⊤ := by
          intro htop
          have hInorm : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
          rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hInorm with hbot | hItop
          · exact hne hbot
          · change Nat.card I = _ at hIcard; rw [hItop, Subgroup.card_top, hcard] at hIcard; omega
        have hNlt : Nat.card N < 60 := by
          by_contra hge'; exact hNne (Subgroup.eq_top_of_card_eq N (by
            have := Nat.le_of_dvd (by decide) hNdvd; omega))
        have hle60 : Nat.card N ≤ 60 := Nat.le_of_dvd (by decide) hNdvd
        have hNcases : Nat.card N = 12 ∨ Nat.card N = 20 := by
          obtain ⟨d, hd⟩ := h4dvd
          rw [hd] at hNdvd h8le hNlt
          have hd_dvd : d ∣ 15 := by obtain ⟨r, hr⟩ := hNdvd; exact ⟨r, by nlinarith⟩
          have hd_le : d ≤ 15 := Nat.le_of_dvd (by decide) hd_dvd
          have hd_cases : d = 3 ∨ d = 5 := by interval_cases d <;> omega
          rcases hd_cases with rfl | rfl <;> (rw [hd]; decide)
        have hNfac := two_mul_card_dvd_index_factorial hnc hNne
        have hm := N.card_mul_index; rw [hcard] at hm hNfac
        rcases hNcases with h12 | h20
        · rw [h12] at hm; exact ⟨N, by omega⟩
        · exfalso; rw [h20] at hm; rw [(by omega : N.index = 3)] at hNfac; exact absurd hNfac (by decide)
  obtain ⟨M, hidx5⟩ := hex5
  obtain ⟨ψ, hψinj⟩ := embed_alternatingGroup_of_index hnc hidx5 (by decide)
  have hA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have := card_alternatingGroup_fin 5 (by decide); change 2 * Nat.card (alternatingGroup (Fin 5)) = 120 at this; omega
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr
      ⟨hψinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hA5]⟩
  exact ⟨MulEquiv.ofBijective ψ hbij⟩

lemma identify {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (hu : Nat.card G ≤ 100) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have h := simple_card_mem_allowed hnc (by omega)
  simp only [allowedOrders, List.mem_cons, List.not_mem_nil, or_false] at h
  have hn : Nat.card G ≠ 56 := no_simple_56 hnc
  apply iso_A5_of_card_60 hnc
  omega

end Erdos1160SimpleGroupsLe300

namespace FiveInterval

abbrev I := Fin 60

def row (i : Nat) : Nat :=
  [0xefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,
   0x8e28607de75c6da658e37dbbeb9d35cf1cb0b2baafbada299e59a44503d65d54d448c38d1440ca2c91c8180081,
   0xb2baafbada299e59a481f7a38a171d6d9698efae78df6d74cf2c704d449044f5d654d30e1c81841432ca241002,
   0xbafb69a27b2baa6925ebbe75d33e37db2c315134975954113cd38c81f7a38a171d6d96982061cb24a042004143,
   0xd74cfaef9df8db0cb15d65544d24503ce34cbafb69a27b2baa69258a385d71b81f79a61924b2820402061c50c4,
   0x5134975954113cd38ca689eebedaecaa49a5d74cfaef9df8db0cb171d6df81e8a385865a04200620724b283105,
   0xdf8db4d73efae71c328a385d71b81f79a61959755140f51348e30dbeeb6caeaa689e69642892c50c40800481c6,
   0x59755140f51348e30dd35cf7e36ebbe70c7275c6e28e17e0798699a689eebedaecaa49a508004928b0c5106207,
   0x75c6e28e17e07986994503d65d54d448c38ddf8db4d73efae71c32aecaa8a67beeb659260c51000812892c7188,
   0x7e079c75b8e285961aaecaa8a67beeb659264113d351259754c34ee37dbbeb9d35cf1cb010314718800108a2c9,
   0xa299ebb2abafb649664d449044f5d654d30e7e079c75b8e285961aebbe75d33e37db2c3118720100210314b24a,
   0x4113d351259754c34e71d6df81e8a385865aa299ebb2abafb64966d35cf7e36ebbe70c7200108310518720928b,
   0xbedbacaab9a5929a27ef9eb8db7cb1c35d3381e7e386265a61c75b20718b2891050c10805134975954113cd38c,
   0xe36dfbe7ac72c34d738e18a079f69961d71bbedbacaab9a5929a2728b24510320718200159755140f51348e30d,
   0x81e7e386265a61c75bb2aaefb6e966928a67e36dfbe7ac72c34d731050c720628b2400424113d351259754c34e,
   0xe7beb2c70e36df5cf4b6fba6964b2aae99e82ca2481c61440c20408e18a079f69961d71b5d559449338d31140f,
   0x2ca2481c61440c2040cb1c39efadb8df3d749a592dbeeaacae7a686996218e27a07db75c38d3155d64944cf450,
   0x9a592dbeeaacae7a6820718b2891050c1080e7beb2c70e36df5cf47a07d96988e189c6dd4944cd38c5d55903d1,
   0x86389a65881e7dd6dcdb8df1cb0ef9eb4cf51440ca2c91c8180081b2aaefb6e966928a6744f41655730e353512,
   0xc72c36e37e7beb3d3528b24510320718200186389a65881e7dd6dcb6fba6964b2aae99e85565ce30d44f414493,
   0x1440ca2c91c81800816996218e27a07db75cc72c36e37e7beb3d3596692ab2bb6fba7a2930e34f4505565d24d4,
   0xaacae59a4bedba89e97a07d96988e189c6dd1c81841432ca241002ef9eb8db7cb1c35d334d25103d134c397595,
   0x1c81841432ca24100296692ab2bb6fba7a2965a61e81f86389b71dcb1c39efadb8df3d7434c3924d43d04555d6,
   0x65a61e81f86389b71d1050c720628b240042aacae59a4bedba89e9db8df1cb0ef9eb4cf53d044c34e4d2516557,
   0xeb9ef5cf4cb0c78df6badbe99e89a496caea5d559449338d31140f2c92881870810051038e28607de75c6da658,
   0x5d559449338d31140fd73d3ae7bc32c77e36a67a2eb6f92696bb2a0810092ca1881c314475c6e28e17e0798699,
   0xa67a2eb6f92696bb2a5124d755634e31044feb9ef5cf4cb0c78df61881c10802c92840c57e079c75b8e285961a,
   0xb6ebe6925a67a2caabe7aef2c31d73d38db72061cb24a0420041435124d755634e31044f81e7e386265a61c75b,
   0xcb0c79ebbcf5d36e372c9288187081005103b6ebe6925a67a2caab55758e34c5124d13d086389a65881e7dd6dc,
   0x2061cb24a0420041439a496dbaf9e9a2ab2bcb0c79ebbcf5d36e3734e31251355758f41165a61e81f86389b71d,
   0xcf5d30cb1eb9ef7db855758e34c5124d13d024b2820402061c50c4badbe99e89a496caea8a18dd6dc6986607de,
   0x24b2820402061c50c4c32c73d74e7aef6df838d3155d64944cf4509a496dbaf9e9a2ab2b6986618a36dd71e81f,
   0x38d3155d64944cf4500810092ca1881c3144cf5d30cb1eb9ef7db89e9a249a5badbebaac6dd7186998a18df7a0,
   0x4944cd38c5d55903d19e9a249a5badbebaac04200620724b283105d73d3ae7bc32c77e3671b75f7a06196a28e1,
   0x926967a68b6ebeaaec1881c10802c92840c54944cd38c5d55903d1e7aef2c31d73d38db779f81961a71b763862,
   0x4200620724b28310534e31251355758f411926967a68b6ebeaaecc32c73d74e7aef6df861969b71d79f8218a3,
   0x8a18dd6dc6986607dedf6e34cf5c70cbbeb944f41655730e35351214310a24b002047206b2baafbada299e59a4,
   0xd33d77db8c31cbaef95955d13d038c3544d28a18dd6dc6986607de24a2c2001143108187bafb69a27b2baa6925,
   0x44f41655730e35351275b72286361a65f81ed33d77db8c31cbaef900204314424a2c61c8a299ebb2abafb64966,
   0xdb7e31c32d33d7be7a8628da61975b72079f2892c50c40800481c65955d13d038c3544d2bedbacaab9a5929a27,
   0x2892c50c40800481c6c70cb6df8cf4d79efa6986618a36dd71e81f38c3555973d14125139a592dbeeaacae7a68,
   0x6986618a36dd71e81f14310a24b002047206db7e31c32d33d7be7a3d140c38d5955d3494aacae59a4bedba89e9,
   0x5565ce30d44f414493cf4d70c72df6e3ae7b08004928b0c510620775b72286361a65f81ea67a2eb6f92696bb2a,
   0xc31cb3d35db7e39ebb24a2c20011431081875565ce30d44f4144938628da61975b72079fb6ebe6925a67a2caab,
   0x8004928b0c510620738c3555973d1412513c31cb3d35db7e39ebb61a65b75c8628de7e0926967a68b6ebeaaec,
   0x6dd7186998a18df7a03d140c38d5955d34940c51000812892c7188df6e34cf5c70cbbeb9aeab289e99649afbad,
   0xc51000812892c718861a65b75c8628de7e030e34f4505565d24d4c70cb6df8cf4d79efa9649aaaec9e8a6dbee,
   0x30e34f4505565d24d400204314424a2c61c86dd7186998a18df7a0cf4d70c72df6e3ae7b9e8a64966aeab2eb6f,
   0xaeab289e99649afbad7de81c6dd6586a38a14d25103d134c3975951c62040c504008b289efae78df6d74cf2c70,
   0x4d25103d134c397595a27a6baac9259aebed71b75f7a06196a28e10400861c80c41492cad74cfaef9df8db0cb1,
   0x71b75f7a06196a28e140f45349430d3965d5aeab289e99649afbad0c41400421c620a24bdf8db4d73efae71c32,
   0x79f81961a71b763862aabb25926a27a6fb6e10314718800108a2c940f45349430d3965d5e36dfbe7ac72c34d73,
   0x9649aaaec9e8a6dbee1c62040c504008b28979f81961a71b76386249350d30e40f457556e7beb2c70e36df5cf4,
   0x10314718800108a2c965869e7e06dc7618e29649aaaec9e8a6dbee30d38f411493515597c72c36e37e7beb3d35,
   0x9e8a64966aeab2eb6f49350d30e40f45755618720100210314b24a7de81c6dd6586a38a1eb9ef5cf4cb0c78df6,
   0x18720100210314b24a9259a7a29aabb2dbaf34c3924d43d04555d665869e7e06dc7618e2cb0c79ebbcf5d36e37,
   0x34c3924d43d04555d60400861c80c41492ca9e8a64966aeab2eb6f6dc75865a7de822863cf5d30cb1eb9ef7db8,
   0x3d044c34e4d25165576dc75865a7de82286300108310518720928ba27a6baac9259aebedd33d77db8c31cbaef9,
   0x61969b71d79f8218a30c41400421c620a24b3d044c34e4d2516557aabb25926a27a6fb6edb7e31c32d33d7be7a,
   0x108310518720928b30d38f41149351559761969b71d79f8218a39259a7a29aabb2dbafc31cb3d35db7e39ebb].getD i 0

def masks : List Nat :=
  [0x1, 0x7, 0x9, 0x51, 0x101, 0x221, 0x481, 0x801, 0x909, 0xfff, 0x1001, 0x2001, 0x4001, 0x7007, 0x1008001, 0x8000001, 0x9009009, 0x40000001, 0x200000001, 0x248000481, 0x2000080001, 0x8010000001, 0x20000000001, 0x22000084101, 0x80000000001, 0x80040002001, 0x8a05108a051, 0x800000000001, 0x808210000801, 0x8a0000000221, 0x1200100010001, 0x2000000400001, 0x4040400100001, 0x8000020000001, 0x10010000000001, 0x20000000000001, 0x20020008000001, 0x22000000402801, 0x38038038000007, 0x40004080800001, 0x60084280801101, 0x80000000000001, 0x80000200004001, 0x84060440101801, 0x8a00022140c221, 0x90090000000009, 0x100400004040001, 0x200001800020001, 0x280801808022101, 0x400100002200001, 0x420900042204009, 0x800000000000001, 0x800800000001001, 0x801280108014801, 0x808000060000101, 0x812812000481481, 0x8a0000000000051, 0x900420204042009, 0xfffffffffffffff]

def times (i j : I) : I :=
  ⟨((row i.val >>> (6*j.val)) % 64) % 60, Nat.mod_lt _ (by decide)⟩

def has (m : Nat) (i : I) := m.testBit i.val

def put (m : Nat) (i : I) := m ||| (2 ^ i.val)

inductive Cert where
  | branch : I → Cert → Cert → Cert
  | force : I → I → Cert → Cert
  | clash : I → Cert
  | leaf : Cert

def check : Cert → Nat → Nat → Bool
  | .branch i y n, m, r => check y (put m i) r && check n m (put r i)
  | .force i j t, m, r => has m i && has m j && check t (put m (times i j)) r
  | .clash i, m, r => has m i && has r i
  | .leaf, m, r => ((m ||| r) == 2^60-1) && masks.contains m

private theorem add_bit (P : I → Prop) (m : Nat) (i : I)
    (h : ∀ j, has m j = true → P j) (hi : P i) :
    ∀ j, has (put m i) j = true → P j := by
  intro j hj
  simp only [has, put, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq] at hj
  rcases hj with hx | hx
  · exact h j hx
  · exact Fin.ext hx ▸ hi

theorem sound (P : I → Prop) (closed : ∀ i j, P i → P j → P (times i j))
    (t : Cert) (m r : Nat) (hc : check t m r = true)
    (hm : ∀ j, has m j = true → P j) (hr : ∀ j, has r j = true → ¬ P j) :
    ∃ b ∈ masks, ∀ j, has b j = true ↔ P j := by
  induction t generalizing m r with
  | branch i y n iy inn =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : P i
    · exact iy _ _ hc.1 (add_bit P m i hm h) hr
    · exact inn _ _ hc.2 hm (add_bit (fun j => ¬ P j) r i hr h)
  | force i j t ih =>
    simp only [check, Bool.and_eq_true] at hc
    exact ih _ _ hc.2 (add_bit P m _ hm (closed i j (hm i hc.1.1) (hm j hc.1.2))) hr
  | clash i =>
    simp only [check, Bool.and_eq_true] at hc
    exact (hr i hc.2 (hm i hc.1)).elim
  | leaf =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    refine ⟨m, hc.2, fun i => ⟨hm i, fun hi => ?_⟩⟩
    have hu := congrArg (fun n : Nat => n.testBit i.val) hc.1
    simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt,
      Bool.or_eq_true] at hu
    exact hu.resolve_right (fun h => hr i h hi)

private def c0 : Cert := (.force 12 2 (.force 12 1 (.force 3 12 (.force 4 12 (.force 5 12 (.force 6 12 (.force 7 12 (.force 8 12 (.force 9 12 (.force 10 12 (.force 11 12 (.force 12 3 (.force 12 4 (.force 12 5 (.force 12 6 (.force 12 7 (.force 12 8 (.force 12 9 (.force 12 10 (.force 12 11 (.force 26 6 (.force 26 7 (.force 26 8 (.force 50 48 (.force 50 50 (.force 50 49 (.force 38 36 (.force 38 38 (.force 38 37 (.force 38 9 (.force 38 11 (.force 38 10 (.force 38 6 (.force 38 8 (.force 38 7 (.force 50 24 (.force 50 25 (.force 50 26 (.force 50 6 (.force 50 7 (.force 50 8 (.force 50 3 (.force 50 4 (.force 50 5 (.force 50 9 (.force 50 11 (.force 50 10 (.leaf))))))))))))))))))))))))))))))))))))))))))))))))

private def c1 : Cert := (.branch 51 (.force 5 51 (.clash 15)) (.branch 52 (.force 5 52 (.clash 17)) (.branch 53 (.force 5 53 (.clash 16)) (.branch 54 (.force 7 54 (.clash 15)) (.branch 55 (.force 7 55 (.clash 16)) (.branch 56 (.force 7 56 (.clash 17)) (.branch 57 (.force 11 57 (.clash 15)) (.branch 58 (.force 11 58 (.clash 17)) (.branch 59 (.force 11 59 (.clash 16)) (.leaf))))))))))

private def c2 : Cert := (.branch 42 (.force 10 42 (.clash 15)) (.branch 43 (.force 10 43 (.clash 17)) (.branch 44 (.force 10 44 (.clash 16)) (.branch 45 (.force 8 45 (.clash 15)) (.branch 46 (.force 8 46 (.clash 16)) (.branch 47 (.force 8 47 (.clash 17)) (.branch 48 (.force 5 48 (.clash 12)) (.branch 49 (.force 7 49 (.clash 12)) (.branch 50 (.force 11 50 (.clash 12)) c1)))))))))

private def c3 : Cert := (.branch 33 (.force 9 33 (.clash 15)) (.branch 34 (.force 9 34 (.clash 17)) (.branch 35 (.force 9 35 (.clash 16)) (.branch 36 (.force 4 36 (.clash 12)) (.branch 37 (.force 10 37 (.clash 12)) (.branch 38 (.force 8 38 (.clash 12)) (.branch 39 (.force 4 39 (.clash 15)) (.branch 40 (.force 4 40 (.clash 16)) (.branch 41 (.force 4 41 (.clash 17)) c2)))))))))

private def c4 : Cert := (.branch 24 (.force 3 24 (.clash 12)) (.branch 25 (.force 6 25 (.clash 12)) (.branch 26 (.force 9 26 (.clash 12)) (.branch 27 (.force 3 27 (.clash 15)) (.branch 28 (.force 3 28 (.clash 17)) (.branch 29 (.force 3 29 (.clash 16)) (.branch 30 (.force 6 30 (.clash 15)) (.branch 31 (.force 6 31 (.clash 16)) (.branch 32 (.force 6 32 (.clash 17)) c3)))))))))

private def c5 : Cert := (.branch 15 (.force 15 3 (.clash 12)) (.branch 16 (.force 16 9 (.clash 12)) (.branch 17 (.force 17 6 (.clash 12)) (.branch 18 (.force 18 5 (.clash 12)) (.branch 19 (.force 19 7 (.clash 12)) (.branch 20 (.force 20 11 (.clash 12)) (.branch 21 (.force 21 4 (.clash 12)) (.branch 22 (.force 22 10 (.clash 12)) (.branch 23 (.force 23 8 (.clash 12)) c4)))))))))

private def c6 : Cert := (.branch 51 (.force 51 12 (.clash 21)) (.branch 52 (.force 52 13 (.clash 21)) (.branch 53 (.force 53 14 (.clash 21)) (.branch 54 (.force 1 54 (.clash 30)) (.branch 55 (.force 1 55 (.clash 31)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 58 (.clash 25)) (.branch 59 (.force 14 59 (.clash 32)) (.leaf))))))))))

private def c7 : Cert := (.branch 42 (.force 42 12 (.clash 30)) (.branch 43 (.force 13 43 (.clash 30)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 46 (.clash 26)) (.branch 47 (.force 2 47 (.clash 32)) (.branch 48 (.force 48 12 (.clash 9)) (.branch 49 (.force 49 14 (.clash 9)) (.branch 50 (.force 50 13 (.clash 9)) c6)))))))))

private def c8 : Cert := (.branch 33 (.force 12 33 (.clash 31)) (.branch 34 (.force 34 34 (.clash 20)) (.branch 35 (.force 12 35 (.clash 32)) (.branch 36 (.force 36 12 (.clash 6)) (.branch 37 (.force 37 13 (.clash 6)) (.branch 38 (.force 38 14 (.clash 6)) (.branch 39 (.force 39 12 (.clash 18)) (.branch 40 (.force 40 14 (.clash 18)) (.branch 41 (.force 41 13 (.clash 18)) c7)))))))))

private def c9 : Cert := (.branch 24 (.force 24 12 (.clash 3)) (.branch 25 (.force 25 14 (.clash 3)) (.branch 26 (.force 26 13 (.clash 3)) (.branch 27 (.force 27 12 (.clash 15)) (.branch 28 (.force 28 13 (.clash 15)) (.branch 29 (.force 29 14 (.clash 15)) (.branch 30 (.force 1 30 (.force 14 30 (.force 58 45 (.clash 5)))) (.branch 31 (.force 31 31 (.clash 23)) (.branch 32 (.force 32 1 (.clash 30)) c8)))))))))

private def c10 : Cert := (.force 12 2 (.force 12 1 (.branch 15 (.force 12 15 (.clash 3)) (.branch 16 (.force 12 16 (.clash 5)) (.branch 17 (.force 12 17 (.clash 4)) (.branch 18 (.force 13 18 (.clash 3)) (.branch 19 (.force 13 19 (.clash 4)) (.branch 20 (.force 13 20 (.clash 5)) (.branch 21 (.force 14 21 (.clash 3)) (.branch 22 (.force 14 22 (.clash 5)) (.branch 23 (.force 14 23 (.clash 4)) c9)))))))))))

private def c11 : Cert := (.branch 48 (.force 29 48 (.clash 3)) (.branch 49 (.force 29 49 (.clash 5)) (.branch 50 (.force 29 50 (.clash 4)) (.branch 54 (.force 54 28 (.clash 3)) (.branch 55 (.force 55 52 (.clash 3)) (.branch 56 (.force 56 41 (.clash 3)) (.branch 57 (.force 53 57 (.clash 5)) (.branch 58 (.force 53 58 (.clash 3)) (.branch 59 (.force 53 59 (.clash 4)) (.leaf))))))))))

private def c12 : Cert := (.branch 36 (.force 28 36 (.clash 3)) (.branch 37 (.force 28 37 (.clash 4)) (.branch 38 (.force 28 38 (.clash 5)) (.branch 42 (.force 42 29 (.clash 3)) (.branch 43 (.force 52 43 (.clash 3)) (.branch 44 (.force 44 53 (.clash 3)) (.branch 45 (.force 41 45 (.clash 4)) (.branch 46 (.force 41 46 (.clash 3)) (.branch 47 (.force 41 47 (.clash 5)) c11)))))))))

private def c13 : Cert := (.force 1 27 (.force 2 27 (.force 27 1 (.force 27 2 (.force 28 29 (.force 29 39 (.force 29 27 (.force 29 28 (.branch 30 (.force 39 30 (.clash 4)) (.branch 31 (.force 39 31 (.clash 3)) (.branch 32 (.force 39 32 (.clash 5)) (.branch 33 (.force 51 33 (.clash 5)) (.branch 34 (.force 51 34 (.clash 3)) (.branch 35 (.force 51 35 (.clash 4)) c12))))))))))))))

private def c14 : Cert := (.branch 51 (.force 1 51 (.clash 27)) (.branch 52 (.force 1 52 (.clash 28)) (.branch 53 (.force 1 53 (.clash 29)) (.branch 54 (.force 1 54 (.clash 30)) (.branch 55 (.force 1 55 (.clash 31)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 58 (.clash 25)) (.branch 59 (.force 1 59 (.clash 35)) (.leaf))))))))))

private def c15 : Cert := (.branch 42 (.force 2 42 (.clash 33)) (.branch 43 (.force 2 43 (.clash 34)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 46 (.clash 26)) (.branch 47 (.force 2 47 (.clash 32)) (.branch 48 (.force 1 48 (.clash 24)) (.branch 49 (.force 49 49 (.clash 22)) (.branch 50 (.force 1 50 (.clash 26)) c14)))))))))

private def c16 : Cert := (.branch 33 (.force 2 33 (.force 57 57 (.clash 17))) (.branch 34 (.force 34 34 (.clash 20)) (.branch 35 (.force 35 2 (.clash 33)) (.branch 36 (.force 2 36 (.clash 24)) (.branch 37 (.force 37 37 (.clash 19)) (.branch 38 (.force 2 38 (.clash 25)) (.branch 39 (.force 2 39 (.clash 27)) (.branch 40 (.force 2 40 (.clash 29)) (.branch 41 (.force 2 41 (.clash 28)) c15)))))))))

private def c17 : Cert := (.branch 23 (.force 1 23 (.clash 17)) (.branch 24 (.force 24 24 (.clash 15)) (.branch 25 (.force 25 2 (.clash 24)) (.branch 26 (.force 26 1 (.clash 24)) (.branch 27 c13 (.branch 28 (.force 28 1 (.clash 27)) (.branch 29 (.force 29 2 (.clash 27)) (.branch 30 (.force 1 30 (.force 45 45 (.clash 16))) (.branch 31 (.force 31 31 (.clash 23)) (.branch 32 (.force 32 1 (.clash 30)) c16))))))))))

private def c18 : Cert := (.branch 14 (.force 14 2 (.clash 12)) (.branch 15 (.force 1 15 (.force 15 15 (.force 24 18 (.clash 7)))) (.branch 16 (.force 16 2 (.clash 15)) (.branch 17 (.force 17 1 (.clash 15)) (.branch 18 (.force 2 18 (.clash 15)) (.branch 19 (.force 2 19 (.clash 17)) (.branch 20 (.force 2 20 (.clash 16)) (.branch 21 (.force 1 21 (.clash 15)) (.branch 22 (.force 1 22 (.clash 16)) c17)))))))))

private def c19 : Cert := (.branch 4 (.force 4 1 (.clash 3)) (.branch 5 (.force 5 2 (.clash 3)) (.branch 6 (.force 2 6 (.clash 3)) (.branch 7 (.force 2 7 (.clash 5)) (.branch 8 (.force 2 8 (.clash 4)) (.branch 9 (.force 1 9 (.clash 3)) (.branch 10 (.force 1 10 (.clash 4)) (.branch 11 (.force 1 11 (.clash 5)) (.branch 12 c10 (.branch 13 (.force 13 1 (.clash 12)) c18))))))))))

private def c20 : Cert := (.branch 51 (.force 11 51 (.clash 21)) (.branch 52 (.force 11 52 (.clash 23)) (.branch 53 (.force 11 53 (.clash 22)) (.branch 54 (.force 11 54 (.clash 18)) (.branch 55 (.force 11 55 (.clash 20)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 11 57 (.clash 15)) (.branch 58 (.force 11 58 (.clash 17)) (.branch 59 (.force 11 59 (.clash 16)) (.leaf))))))))))

private def c21 : Cert := (.branch 42 (.force 8 42 (.clash 21)) (.branch 43 (.force 8 43 (.clash 23)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 8 45 (.clash 15)) (.branch 46 (.force 8 46 (.clash 16)) (.branch 47 (.force 8 47 (.clash 17)) (.branch 48 (.force 11 48 (.clash 14)) (.branch 49 (.force 11 49 (.clash 13)) (.branch 50 (.force 11 50 (.clash 12)) c20)))))))))

private def c22 : Cert := (.branch 33 (.force 3 33 (.clash 18)) (.branch 34 (.force 3 34 (.clash 19)) (.branch 35 (.force 3 35 (.clash 20)) (.branch 36 (.force 8 36 (.clash 13)) (.branch 37 (.force 8 37 (.clash 14)) (.branch 38 (.force 8 38 (.clash 12)) (.branch 39 (.force 8 39 (.clash 18)) (.branch 40 (.force 8 40 (.clash 20)) (.branch 41 (.force 8 41 (.clash 19)) c21)))))))))

private def c23 : Cert := (.branch 24 (.force 3 24 (.clash 12)) (.branch 25 (.force 3 25 (.clash 14)) (.branch 26 (.force 3 26 (.clash 13)) (.branch 27 (.force 3 27 (.clash 15)) (.branch 28 (.force 3 28 (.clash 17)) (.branch 29 (.force 3 29 (.clash 16)) (.branch 30 (.force 3 30 (.clash 21)) (.branch 31 (.force 3 31 (.clash 22)) (.branch 32 (.force 3 32 (.clash 23)) c22)))))))))

private def c24 : Cert := (.branch 15 (.force 15 3 (.clash 12)) (.branch 16 (.force 16 11 (.clash 14)) (.branch 17 (.force 17 8 (.clash 13)) (.branch 18 (.force 18 3 (.clash 13)) (.branch 19 (.force 19 8 (.clash 14)) (.branch 20 (.force 20 11 (.clash 12)) (.branch 21 (.force 21 3 (.clash 14)) (.branch 22 (.force 22 11 (.clash 13)) (.branch 23 (.force 23 8 (.clash 12)) c23)))))))))

private def c25 : Cert := (.force 3 8 (.branch 9 (.force 11 9 (.clash 2)) (.branch 10 (.force 11 10 (.clash 1)) (.branch 12 (.force 12 3 (.force 12 8 (.force 8 23 (.force 23 15 (.force 58 43 (.clash 1)))))) (.branch 13 (.force 3 13 (.force 8 13 (.force 11 13 (.force 36 36 (.force 49 26 (.force 57 34 (.clash 1))))))) (.branch 14 (.force 11 14 (.force 14 3 (.force 48 11 (.force 21 21 (.force 59 58 (.clash 1)))))) c24))))))

private def c26 : Cert := (.branch 51 (.force 51 27 (.clash 2)) (.branch 52 (.force 52 15 (.clash 17)) (.branch 53 (.force 53 15 (.clash 20)) (.branch 54 (.force 54 27 (.clash 5)) (.branch 55 (.force 55 27 (.clash 17)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 27 (.clash 8)) (.branch 58 (.force 58 27 (.clash 20)) (.branch 59 (.force 59 27 (.clash 32)) (.leaf))))))))))

private def c27 : Cert := (.branch 42 (.force 42 27 (.clash 4)) (.branch 43 (.force 43 27 (.clash 16)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 24 (.clash 8)) (.branch 46 (.force 46 24 (.clash 20)) (.branch 47 (.force 47 24 (.clash 32)) (.branch 48 (.force 48 15 (.clash 2)) (.branch 49 (.force 49 15 (.clash 5)) (.branch 50 (.force 50 15 (.clash 8)) c26)))))))))

private def c28 : Cert := (.branch 33 (.force 33 24 (.clash 5)) (.branch 34 (.force 27 34 (.clash 6)) (.branch 35 (.force 27 35 (.clash 8)) (.branch 36 (.force 36 15 (.clash 1)) (.branch 37 (.force 37 15 (.clash 4)) (.branch 38 (.force 38 12 (.clash 8)) (.branch 39 (.force 39 27 (.clash 1)) (.branch 40 (.force 40 15 (.clash 16)) (.branch 41 (.force 41 12 (.clash 20)) c27)))))))))

private def c29 : Cert := (.branch 22 (.force 12 22 (.clash 7)) (.branch 23 (.force 12 23 (.clash 8)) (.branch 25 (.force 15 25 (.clash 1)) (.branch 26 (.force 15 26 (.clash 2)) (.branch 28 (.force 27 28 (.clash 2)) (.branch 29 (.force 27 29 (.clash 1)) (.branch 30 (.force 30 24 (.clash 4)) (.branch 31 (.force 15 31 (.clash 7)) (.branch 32 (.force 15 32 (.clash 8)) c28)))))))))

private def c30 : Cert := (.force 3 12 (.force 12 3 (.force 15 12 (.branch 13 (.force 13 12 (.clash 1)) (.branch 14 (.force 12 14 (.clash 1)) (.branch 16 (.force 24 16 (.clash 1)) (.branch 17 (.force 24 17 (.clash 2)) (.branch 18 (.force 18 24 (.clash 1)) (.branch 19 (.force 24 19 (.clash 6)) (.branch 20 (.force 24 20 (.clash 8)) (.branch 21 (.force 21 24 (.clash 2)) c29)))))))))))

private def c31 : Cert := (.branch 49 (.force 46 49 (.clash 6)) (.branch 50 (.force 50 18 (.clash 2)) (.branch 51 (.force 51 33 (.clash 5)) (.branch 52 (.force 52 41 (.clash 1)) (.branch 53 (.force 53 59 (.clash 4)) (.branch 54 (.force 46 54 (.clash 1)) (.branch 55 (.force 55 56 (.clash 1)) (.branch 57 (.force 59 57 (.clash 2)) (.branch 58 (.force 59 58 (.clash 1)) (.leaf))))))))))

private def c32 : Cert := (.branch 38 (.force 38 18 (.clash 4)) (.branch 39 (.force 41 39 (.clash 1)) (.branch 40 (.force 41 40 (.clash 2)) (.branch 42 (.force 42 33 (.clash 1)) (.branch 43 (.force 43 41 (.clash 5)) (.branch 44 (.force 44 59 (.clash 2)) (.branch 45 (.force 56 45 (.clash 2)) (.branch 47 (.force 56 47 (.clash 1)) (.branch 48 (.force 48 18 (.clash 5)) c31)))))))))

private def c33 : Cert := (.branch 28 (.force 28 41 (.clash 2)) (.branch 29 (.force 18 29 (.clash 7)) (.branch 30 (.force 30 26 (.clash 5)) (.branch 31 (.force 31 56 (.clash 2)) (.branch 32 (.force 32 46 (.clash 1)) (.branch 34 (.force 33 34 (.clash 2)) (.branch 35 (.force 35 59 (.clash 1)) (.branch 36 (.force 41 36 (.clash 6)) (.branch 37 (.force 37 18 (.clash 1)) c32)))))))))

private def c34 : Cert := (.branch 17 (.force 17 41 (.clash 4)) (.branch 19 (.force 26 19 (.clash 2)) (.branch 20 (.force 26 20 (.clash 1)) (.branch 21 (.force 21 26 (.clash 1)) (.branch 22 (.force 22 56 (.clash 4)) (.branch 23 (.force 23 46 (.clash 5)) (.branch 24 (.force 18 24 (.clash 1)) (.branch 25 (.force 18 25 (.clash 2)) (.branch 27 (.force 27 26 (.clash 4)) c33)))))))))

private def c35 : Cert := (.branch 49 (.force 49 21 (.clash 2)) (.branch 50 (.force 50 21 (.clash 5)) (.branch 51 (.force 53 51 (.clash 2)) (.branch 52 (.force 53 52 (.clash 1)) (.branch 54 (.force 54 30 (.clash 2)) (.branch 55 (.force 55 53 (.clash 4)) (.branch 56 (.force 56 47 (.clash 1)) (.branch 57 (.force 44 57 (.clash 1)) (.branch 59 (.force 59 58 (.clash 1)) (.leaf))))))))))

private def c36 : Cert := (.branch 38 (.force 38 21 (.clash 1)) (.branch 39 (.force 39 30 (.clash 4)) (.branch 40 (.force 40 53 (.clash 2)) (.branch 41 (.force 41 47 (.clash 5)) (.branch 42 (.force 58 42 (.clash 2)) (.branch 43 (.force 58 43 (.clash 1)) (.branch 45 (.force 47 45 (.clash 1)) (.branch 46 (.force 47 46 (.clash 2)) (.branch 48 (.force 44 48 (.clash 7)) c35)))))))))

private def c37 : Cert := (.branch 28 (.force 30 28 (.clash 6)) (.branch 29 (.force 29 53 (.clash 1)) (.branch 31 (.force 30 31 (.clash 1)) (.branch 32 (.force 30 32 (.clash 2)) (.branch 33 (.force 33 25 (.clash 4)) (.branch 34 (.force 34 44 (.clash 1)) (.branch 35 (.force 35 58 (.clash 2)) (.branch 36 (.force 36 21 (.clash 4)) (.branch 37 (.force 47 37 (.clash 7)) c36)))))))))

private def c38 : Cert := (.branch 17 (.force 25 17 (.clash 6)) (.branch 18 (.force 18 25 (.clash 2)) (.branch 19 (.force 19 44 (.clash 5)) (.branch 20 (.force 20 58 (.clash 4)) (.branch 22 (.force 25 22 (.clash 1)) (.branch 23 (.force 25 23 (.clash 2)) (.branch 24 (.force 21 24 (.clash 2)) (.branch 26 (.force 21 26 (.clash 1)) (.branch 27 (.force 27 25 (.clash 5)) c37)))))))))

private def c39 : Cert := (.branch 49 (.force 40 49 (.clash 7)) (.branch 50 (.force 40 50 (.clash 8)) (.branch 51 (.force 40 51 (.clash 1)) (.branch 53 (.force 53 52 (.clash 1)) (.branch 54 (.force 55 54 (.clash 2)) (.branch 56 (.force 55 56 (.clash 1)) (.branch 57 (.force 55 57 (.clash 8)) (.branch 58 (.force 58 43 (.clash 1)) (.branch 59 (.force 59 55 (.clash 4)) (.leaf))))))))))

private def c40 : Cert := (.branch 51 (.force 51 51 (.clash 29)) (.branch 52 (.force 52 52 (.clash 40)) (.branch 53 (.force 3 53 (.clash 44)) (.branch 54 (.force 54 54 (.clash 38)) (.branch 55 (.force 3 55 (.clash 40)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 58 (.clash 25)) (.branch 59 (.force 3 59 (.clash 46)) (.leaf))))))))))

private def c41 : Cert := (.branch 42 (.force 42 3 (.clash 37)) (.branch 43 (.force 43 3 (.clash 40)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 46 (.clash 26)) (.branch 47 (.force 47 3 (.clash 44)) (.branch 48 (.force 3 48 (.clash 37)) (.branch 49 (.force 49 49 (.clash 22)) (.branch 50 (.force 50 50 (.clash 34)) c40)))))))))

private def c42 : Cert := (.branch 40 (.force 40 40 (.force 40 3 (.force 3 40 (.branch 41 (.force 52 41 (.clash 1)) (.branch 42 (.force 43 42 (.clash 1)) (.branch 44 (.force 43 44 (.clash 2)) (.branch 45 (.force 52 45 (.clash 8)) (.branch 46 (.force 46 55 (.clash 2)) (.branch 47 (.force 47 43 (.clash 5)) (.branch 48 (.force 40 48 (.clash 6)) c39)))))))))) (.branch 41 (.force 3 41 (.force 56 56 (.clash 18))) c41))

private def c43 : Cert := (.branch 31 (.force 3 31 (.clash 22)) (.branch 32 (.force 3 32 (.clash 23)) (.branch 33 (.force 3 33 (.clash 18)) (.branch 34 (.force 3 34 (.clash 19)) (.branch 35 (.force 3 35 (.clash 20)) (.branch 36 (.force 36 36 (.force 57 57 (.clash 17))) (.branch 37 (.force 37 37 (.clash 19)) (.branch 38 (.force 38 38 (.clash 31)) (.branch 39 (.force 39 39 (.clash 28)) c42)))))))))

private def c44 : Cert := (.branch 22 (.force 22 3 (.clash 17)) (.branch 23 (.force 23 3 (.clash 20)) (.branch 24 (.force 3 24 (.clash 12)) (.branch 25 (.force 3 25 (.clash 14)) (.branch 26 (.force 3 26 (.clash 13)) (.branch 27 (.force 3 27 (.clash 15)) (.branch 28 (.force 3 28 (.clash 17)) (.branch 29 (.force 3 29 (.clash 16)) (.branch 30 (.force 3 30 (.clash 21)) c43)))))))))

private def c45 : Cert := (.branch 16 (.force 16 16 (.force 3 16 (.force 29 3 (.force 29 32 (.force 57 34 (.clash 1)))))) (.branch 17 (.force 17 17 (.force 17 3 (.force 35 3 (.force 22 17 (.force 54 32 (.clash 1)))))) (.branch 18 (.force 18 3 (.clash 13)) (.branch 19 (.force 19 3 (.clash 16)) (.branch 20 (.force 3 20 (.force 20 20 (.force 42 35 (.clash 2)))) (.branch 21 (.force 21 3 (.clash 14)) c44))))))

private def c46 : Cert := (.branch 13 (.force 3 13 (.force 13 3 (.force 18 18 (.force 13 26 (.force 26 3 (.force 26 26 (.force 26 33 (.branch 14 (.force 14 13 (.clash 1)) (.branch 15 (.force 15 26 (.clash 2)) (.branch 16 (.force 13 16 (.clash 7)) c34)))))))))) (.branch 14 (.force 3 14 (.force 14 3 (.force 25 3 (.force 21 21 (.force 14 25 (.force 25 25 (.force 30 21 (.branch 15 (.force 15 25 (.clash 1)) (.branch 16 (.force 16 53 (.clash 5)) c38))))))))) (.branch 15 (.force 15 3 (.clash 12)) c45)))

private def c47 : Cert := (.branch 51 (.force 51 28 (.clash 1)) (.branch 52 (.force 52 39 (.clash 2)) (.branch 53 (.force 53 19 (.clash 16)) (.branch 54 (.force 54 30 (.clash 2)) (.branch 55 (.force 55 28 (.clash 16)) (.branch 56 (.force 56 39 (.clash 5)) (.branch 57 (.force 57 30 (.clash 5)) (.branch 58 (.force 58 43 (.clash 1)) (.branch 59 (.force 59 43 (.clash 16)) (.leaf))))))))))

private def c48 : Cert := (.branch 41 (.force 41 39 (.clash 1)) (.branch 42 (.force 43 42 (.clash 1)) (.branch 44 (.force 43 44 (.clash 2)) (.branch 45 (.force 45 30 (.clash 1)) (.branch 46 (.force 28 46 (.clash 9)) (.branch 47 (.force 47 43 (.clash 5)) (.branch 48 (.force 48 15 (.clash 2)) (.branch 49 (.force 49 15 (.clash 5)) (.branch 50 (.force 50 19 (.clash 1)) c47)))))))))

private def c49 : Cert := (.branch 29 (.force 39 29 (.clash 2)) (.branch 31 (.force 30 31 (.clash 1)) (.branch 32 (.force 30 32 (.clash 2)) (.branch 33 (.force 33 24 (.clash 5)) (.branch 34 (.force 34 43 (.clash 2)) (.branch 35 (.force 30 35 (.clash 9)) (.branch 36 (.force 19 36 (.clash 1)) (.branch 38 (.force 19 38 (.clash 2)) (.branch 40 (.force 28 40 (.clash 1)) c48)))))))))

private def c50 : Cert := (.branch 17 (.force 24 17 (.clash 2)) (.branch 18 (.force 18 24 (.clash 1)) (.branch 20 (.force 37 20 (.clash 2)) (.branch 21 (.force 21 24 (.clash 2)) (.branch 22 (.force 24 22 (.clash 9)) (.branch 23 (.force 23 37 (.clash 1)) (.branch 25 (.force 15 25 (.clash 1)) (.branch 26 (.force 26 19 (.clash 2)) (.branch 27 (.force 39 27 (.clash 1)) c49)))))))))

private def c51 : Cert := (.branch 53 (.force 53 6 (.force 6 53 (.branch 54 (.force 55 54 (.clash 2)) (.branch 56 (.force 55 56 (.clash 1)) (.branch 57 (.force 59 57 (.clash 2)) (.branch 58 (.force 59 58 (.clash 1)) (.leaf))))))) (.branch 54 (.force 54 54 (.clash 38)) (.branch 55 (.force 55 4 (.clash 53)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 58 (.clash 25)) (.branch 59 (.force 4 59 (.clash 53)) (.leaf))))))))

private def c52 : Cert := (.branch 44 (.force 4 44 (.clash 20)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 4 46 (.clash 22)) (.branch 47 (.force 4 47 (.clash 23)) (.branch 48 (.force 48 48 (.clash 45)) (.branch 49 (.force 49 49 (.clash 22)) (.branch 50 (.force 50 50 (.clash 34)) (.branch 51 (.force 51 51 (.clash 29)) (.branch 52 (.force 52 52 (.clash 40)) c51)))))))))

private def c53 : Cert := (.branch 35 (.force 6 35 (.clash 22)) (.branch 36 (.force 4 36 (.clash 12)) (.branch 37 (.force 4 37 (.clash 13)) (.branch 38 (.force 4 38 (.clash 14)) (.branch 39 (.force 4 39 (.clash 15)) (.branch 40 (.force 4 40 (.clash 16)) (.branch 41 (.force 4 41 (.clash 17)) (.branch 42 (.force 4 42 (.clash 18)) (.branch 43 (.force 4 43 (.clash 19)) c52)))))))))

private def c54 : Cert := (.branch 26 (.force 6 26 (.clash 14)) (.branch 27 (.force 6 27 (.clash 18)) (.branch 28 (.force 6 28 (.clash 19)) (.branch 29 (.force 6 29 (.clash 20)) (.branch 30 (.force 6 30 (.clash 15)) (.branch 31 (.force 6 31 (.clash 16)) (.branch 32 (.force 6 32 (.clash 17)) (.branch 33 (.force 6 33 (.clash 21)) (.branch 34 (.force 34 34 (.clash 20)) c53)))))))))

private def c55 : Cert := (.branch 17 (.force 17 6 (.clash 12)) (.branch 18 (.force 18 4 (.clash 14)) (.branch 19 (.force 19 6 (.clash 13)) (.branch 20 (.force 20 6 (.clash 16)) (.branch 21 (.force 21 4 (.clash 12)) (.branch 22 (.force 22 4 (.clash 16)) (.branch 23 (.force 23 6 (.clash 14)) (.branch 24 (.force 6 24 (.clash 13)) (.branch 25 (.force 6 25 (.clash 12)) c54)))))))))

private def c56 : Cert := (.branch 13 (.force 4 13 (.force 13 4 (.force 13 6 (.force 6 13 (.force 24 6 (.force 24 4 (.force 24 37 (.force 19 13 (.branch 14 (.force 14 13 (.clash 1)) (.branch 16 (.force 24 16 (.clash 1)) c50)))))))))) (.branch 14 (.force 4 14 (.force 6 14 (.force 38 4 (.force 26 26 (.force 56 47 (.clash 1)))))) (.branch 15 (.force 15 4 (.clash 13)) (.branch 16 (.force 16 16 (.force 6 16 (.force 32 40 (.clash 8)))) c55))))

private def c57 : Cert := (.branch 48 (.force 22 48 (.clash 2)) (.branch 50 (.force 22 50 (.clash 1)) (.branch 52 (.force 29 52 (.clash 2)) (.branch 53 (.force 29 53 (.clash 1)) (.branch 54 (.force 55 54 (.clash 2)) (.branch 56 (.force 55 56 (.clash 1)) (.branch 57 (.force 57 33 (.clash 2)) (.branch 58 (.force 29 58 (.clash 6)) (.branch 59 (.force 59 55 (.clash 4)) (.leaf))))))))))

private def c58 : Cert := (.branch 39 (.force 39 29 (.clash 2)) (.branch 40 (.force 40 51 (.clash 1)) (.branch 41 (.force 41 22 (.clash 17)) (.branch 42 (.force 42 33 (.clash 1)) (.branch 43 (.force 43 29 (.clash 17)) (.branch 44 (.force 44 51 (.clash 4)) (.branch 45 (.force 45 33 (.clash 4)) (.branch 46 (.force 46 55 (.clash 2)) (.branch 47 (.force 47 55 (.clash 17)) c57)))))))))

private def c59 : Cert := (.branch 28 (.force 51 28 (.clash 1)) (.branch 30 (.force 30 24 (.clash 4)) (.branch 31 (.force 31 55 (.clash 1)) (.branch 32 (.force 33 32 (.clash 6)) (.branch 34 (.force 33 34 (.clash 2)) (.branch 35 (.force 33 35 (.clash 1)) (.branch 36 (.force 36 15 (.clash 1)) (.branch 37 (.force 37 15 (.clash 4)) (.branch 38 (.force 38 22 (.clash 2)) c58)))))))))

private def c60 : Cert := (.branch 17 (.force 24 17 (.clash 2)) (.branch 18 (.force 18 24 (.clash 1)) (.branch 19 (.force 24 19 (.clash 6)) (.branch 20 (.force 20 49 (.clash 2)) (.branch 21 (.force 21 24 (.clash 2)) (.branch 23 (.force 49 23 (.clash 1)) (.branch 25 (.force 25 22 (.clash 1)) (.branch 26 (.force 15 26 (.clash 2)) (.branch 27 (.force 27 29 (.clash 1)) c59)))))))))

private def c61 : Cert := (.branch 51 (.force 5 51 (.clash 15)) (.branch 52 (.force 52 41 (.clash 1)) (.branch 53 (.force 5 53 (.clash 16)) (.branch 54 (.force 54 43 (.clash 12)) (.branch 55 (.force 47 55 (.clash 17)) (.branch 56 (.force 56 47 (.clash 1)) (.branch 57 (.force 47 57 (.clash 13)) (.branch 58 (.force 58 43 (.clash 1)) (.branch 59 (.force 59 47 (.clash 12)) (.leaf))))))))))

private def c62 : Cert := (.branch 51 (.force 5 51 (.clash 15)) (.branch 52 (.force 5 52 (.clash 17)) (.branch 53 (.force 5 53 (.clash 16)) (.branch 54 (.force 5 54 (.clash 21)) (.branch 55 (.force 5 55 (.clash 22)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 5 58 (.clash 19)) (.branch 59 (.force 5 59 (.clash 20)) (.leaf))))))))))

private def c63 : Cert := (.branch 42 (.force 42 5 (.clash 36)) (.branch 43 (.force 43 5 (.clash 41)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 46 (.clash 26)) (.branch 47 (.force 47 9 (.clash 41)) (.branch 48 (.force 5 48 (.clash 12)) (.branch 49 (.force 5 49 (.clash 14)) (.branch 50 (.force 5 50 (.clash 13)) c62)))))))))

private def c64 : Cert := (.branch 40 (.force 40 9 (.clash 36)) (.branch 41 (.force 41 5 (.force 41 9 (.branch 42 (.force 43 42 (.clash 1)) (.branch 44 (.force 43 44 (.clash 2)) (.branch 45 (.force 47 45 (.clash 1)) (.branch 46 (.force 47 46 (.clash 2)) (.branch 48 (.force 5 48 (.clash 12)) (.branch 49 (.force 5 49 (.clash 14)) (.branch 50 (.force 50 41 (.clash 12)) c61))))))))) c63))

private def c65 : Cert := (.branch 31 (.force 9 31 (.clash 20)) (.branch 32 (.force 9 32 (.clash 19)) (.branch 33 (.force 9 33 (.clash 15)) (.branch 34 (.force 9 34 (.clash 17)) (.branch 35 (.force 9 35 (.clash 16)) (.branch 36 (.force 36 36 (.force 36 5 (.force 40 57 (.clash 11)))) (.branch 37 (.force 37 37 (.clash 19)) (.branch 38 (.force 38 38 (.clash 31)) (.branch 39 (.force 39 39 (.clash 28)) c64)))))))))

private def c66 : Cert := (.branch 22 (.force 22 9 (.clash 14)) (.branch 23 (.force 23 9 (.clash 17)) (.branch 24 (.force 9 24 (.clash 14)) (.branch 25 (.force 9 25 (.clash 13)) (.branch 26 (.force 9 26 (.clash 12)) (.branch 27 (.force 9 27 (.clash 21)) (.branch 28 (.force 9 28 (.clash 23)) (.branch 29 (.force 9 29 (.clash 22)) (.branch 30 (.force 9 30 (.clash 18)) c65)))))))))

private def c67 : Cert := (.branch 14 (.force 9 14 (.force 5 14 (.force 14 9 (.force 14 5 (.force 24 9 (.force 24 5 (.force 22 14 (.force 24 49 (.branch 16 (.force 24 16 (.clash 1)) c60))))))))) (.branch 15 (.force 15 5 (.clash 14)) (.branch 16 (.force 16 9 (.clash 12)) (.branch 17 (.force 9 17 (.force 17 17 (.force 35 52 (.clash 11)))) (.branch 18 (.force 18 5 (.clash 12)) (.branch 19 (.force 19 5 (.clash 17)) (.branch 20 (.force 20 9 (.clash 13)) (.branch 21 (.force 21 5 (.clash 13)) c66))))))))

private def c68 : Cert := (.branch 7 (.force 7 9 (.clash 1)) (.branch 8 (.force 8 9 (.clash 4)) (.branch 10 (.force 5 10 (.clash 2)) (.branch 11 (.force 5 11 (.clash 1)) (.branch 12 (.force 9 12 (.force 12 9 (.force 12 5 (.force 48 9 (.force 16 18 (.force 57 34 (.clash 1))))))) (.branch 13 (.force 9 13 (.force 13 9 (.force 50 5 (.force 21 21 (.force 59 58 (.clash 1)))))) c67))))))

private def c69 : Cert := (.branch 48 (.force 22 48 (.clash 2)) (.branch 50 (.force 22 50 (.clash 1)) (.branch 51 (.force 40 51 (.clash 1)) (.branch 53 (.force 53 52 (.clash 1)) (.branch 54 (.force 22 54 (.clash 3)) (.branch 55 (.force 55 52 (.clash 3)) (.branch 56 (.force 56 47 (.clash 1)) (.branch 57 (.force 59 57 (.clash 2)) (.branch 58 (.force 59 58 (.clash 1)) (.leaf))))))))))

private def c70 : Cert := (.branch 36 (.force 19 36 (.clash 1)) (.branch 38 (.force 19 38 (.clash 2)) (.branch 39 (.force 52 39 (.clash 2)) (.branch 41 (.force 52 41 (.clash 1)) (.branch 42 (.force 19 42 (.clash 3)) (.branch 43 (.force 52 43 (.clash 3)) (.branch 44 (.force 44 59 (.clash 2)) (.branch 45 (.force 47 45 (.clash 1)) (.branch 46 (.force 47 46 (.clash 2)) c69)))))))))

private def c71 : Cert := (.branch 27 (.force 27 12 (.clash 15)) (.branch 28 (.force 28 40 (.clash 1)) (.branch 29 (.force 29 52 (.clash 2)) (.branch 30 (.force 30 37 (.clash 15)) (.branch 31 (.force 31 49 (.clash 3)) (.branch 32 (.force 32 47 (.clash 2)) (.branch 33 (.force 33 49 (.clash 15)) (.branch 34 (.force 34 37 (.clash 3)) (.branch 35 (.force 35 59 (.clash 1)) c70)))))))))

private def c72 : Cert := (.branch 16 (.force 16 49 (.clash 1)) (.branch 17 (.force 17 37 (.clash 2)) (.branch 18 (.force 37 18 (.clash 1)) (.branch 20 (.force 20 49 (.clash 2)) (.branch 21 (.force 49 21 (.clash 2)) (.branch 23 (.force 23 37 (.clash 1)) (.branch 24 (.force 24 12 (.clash 3)) (.branch 25 (.force 25 22 (.clash 1)) (.branch 26 (.force 26 19 (.clash 2)) c71)))))))))

private def c73 : Cert := (.branch 51 (.force 51 27 (.clash 2)) (.branch 52 (.force 7 52 (.clash 19)) (.branch 53 (.force 7 53 (.clash 20)) (.branch 54 (.force 54 30 (.clash 2)) (.branch 55 (.force 55 33 (.clash 14)) (.branch 56 (.force 33 56 (.clash 13)) (.branch 57 (.force 57 33 (.clash 2)) (.branch 58 (.force 58 30 (.clash 14)) (.branch 59 (.force 33 59 (.clash 18)) (.leaf))))))))))

private def c74 : Cert := (.branch 42 (.force 42 33 (.clash 1)) (.branch 43 (.force 30 43 (.clash 13)) (.branch 44 (.force 30 44 (.clash 14)) (.branch 45 (.force 45 30 (.clash 1)) (.branch 46 (.force 46 33 (.clash 13)) (.branch 47 (.force 10 47 (.clash 19)) (.branch 48 (.force 7 48 (.clash 13)) (.branch 49 (.force 7 49 (.clash 12)) (.branch 50 (.force 7 50 (.clash 14)) c73)))))))))

private def c75 : Cert := (.branch 32 (.force 30 32 (.clash 2)) (.branch 34 (.force 33 34 (.clash 2)) (.branch 35 (.force 33 35 (.clash 1)) (.branch 36 (.force 36 27 (.clash 13)) (.branch 37 (.force 10 37 (.clash 12)) (.branch 38 (.force 10 38 (.clash 13)) (.branch 39 (.force 39 27 (.clash 1)) (.branch 40 (.force 30 40 (.clash 18)) (.branch 41 (.force 30 41 (.clash 20)) c74)))))))))

private def c76 : Cert := (.branch 51 (.force 7 51 (.clash 18)) (.branch 52 (.force 7 52 (.clash 19)) (.branch 53 (.force 7 53 (.clash 20)) (.branch 54 (.force 7 54 (.clash 15)) (.branch 55 (.force 7 55 (.clash 16)) (.branch 56 (.force 7 56 (.clash 17)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 7 58 (.clash 23)) (.branch 59 (.force 7 59 (.clash 22)) (.leaf))))))))))

private def c77 : Cert := (.branch 42 (.force 10 42 (.clash 15)) (.branch 43 (.force 10 43 (.clash 17)) (.branch 44 (.force 10 44 (.clash 16)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 10 46 (.clash 20)) (.branch 47 (.force 10 47 (.clash 19)) (.branch 48 (.force 7 48 (.clash 13)) (.branch 49 (.force 7 49 (.clash 12)) (.branch 50 (.force 7 50 (.clash 14)) c76)))))))))

private def c78 : Cert := (.branch 33 (.force 7 33 (.clash 27)) (.branch 34 (.force 34 34 (.clash 20)) (.branch 35 (.force 35 10 (.clash 25)) (.branch 36 (.force 10 36 (.clash 14)) (.branch 37 (.force 10 37 (.clash 12)) (.branch 38 (.force 10 38 (.clash 13)) (.branch 39 (.force 10 39 (.clash 21)) (.branch 40 (.force 10 40 (.clash 22)) (.branch 41 (.force 10 41 (.clash 23)) c77)))))))))

private def c79 : Cert := (.branch 27 (.force 27 7 (.force 7 27 (.branch 28 (.force 27 28 (.clash 2)) (.branch 29 (.force 27 29 (.clash 1)) (.branch 31 (.force 30 31 (.clash 1)) c75))))) (.branch 28 (.force 28 7 (.clash 25)) (.branch 29 (.force 29 10 (.clash 26)) (.branch 30 (.force 30 7 (.clash 27)) (.branch 31 (.force 31 31 (.clash 23)) (.branch 32 (.force 32 7 (.clash 26)) c78))))))

private def c80 : Cert := (.branch 18 (.force 18 10 (.clash 15)) (.branch 19 (.force 19 7 (.clash 12)) (.branch 20 (.force 20 10 (.clash 14)) (.branch 21 (.force 21 7 (.clash 15)) (.branch 22 (.force 22 10 (.clash 12)) (.branch 23 (.force 23 7 (.clash 13)) (.branch 24 (.force 24 24 (.clash 15)) (.branch 25 (.force 10 25 (.clash 24)) (.branch 26 (.force 7 26 (.clash 24)) c79)))))))))

private def c81 : Cert := (.branch 12 (.force 10 12 (.force 12 10 (.force 12 7 (.force 7 12 (.force 22 37 (.force 19 22 (.force 22 19 (.force 22 12 (.branch 13 (.force 13 12 (.clash 1)) (.branch 14 (.force 12 14 (.clash 1)) (.branch 15 (.force 12 15 (.clash 3)) c72))))))))))) (.branch 13 (.force 13 10 (.force 13 7 (.force 16 16 (.force 23 23 (.force 54 32 (.clash 1)))))) (.branch 14 (.force 10 14 (.force 7 14 (.force 36 36 (.force 50 50 (.force 57 34 (.clash 1)))))) (.branch 15 (.force 15 15 (.force 15 7 (.force 18 24 (.clash 1)))) (.branch 16 (.force 16 10 (.clash 13)) (.branch 17 (.force 17 7 (.clash 14)) c80))))))

private def c82 : Cert := (.branch 49 (.force 49 23 (.clash 1)) (.branch 50 (.force 50 23 (.clash 3)) (.branch 51 (.force 53 51 (.clash 2)) (.branch 52 (.force 53 52 (.clash 1)) (.branch 55 (.force 31 55 (.clash 1)) (.branch 56 (.force 31 56 (.clash 2)) (.branch 57 (.force 57 33 (.clash 2)) (.branch 58 (.force 58 43 (.clash 1)) (.branch 59 (.force 53 59 (.clash 4)) (.leaf))))))))))

private def c83 : Cert := (.branch 39 (.force 39 31 (.clash 3)) (.branch 40 (.force 40 53 (.clash 2)) (.branch 41 (.force 43 41 (.clash 5)) (.branch 42 (.force 43 42 (.clash 1)) (.branch 44 (.force 43 44 (.clash 2)) (.branch 45 (.force 45 31 (.clash 2)) (.branch 46 (.force 46 54 (.clash 1)) (.branch 47 (.force 23 47 (.clash 4)) (.branch 48 (.force 31 48 (.clash 4)) c82)))))))))

private def c84 : Cert := (.branch 27 (.force 54 27 (.clash 5)) (.branch 28 (.force 54 28 (.clash 3)) (.branch 29 (.force 29 53 (.clash 1)) (.branch 30 (.force 30 31 (.clash 1)) (.branch 32 (.force 54 32 (.clash 1)) (.branch 34 (.force 34 43 (.clash 2)) (.branch 35 (.force 33 35 (.clash 1)) (.branch 36 (.force 23 36 (.clash 2)) (.branch 37 (.force 23 37 (.clash 1)) c83)))))))))

private def c85 : Cert := (.branch 17 (.force 17 38 (.clash 1)) (.branch 18 (.force 18 33 (.clash 3)) (.branch 19 (.force 19 38 (.clash 2)) (.branch 20 (.force 38 20 (.clash 3)) (.branch 21 (.force 38 21 (.clash 1)) (.branch 22 (.force 38 22 (.clash 2)) (.branch 24 (.force 24 12 (.clash 3)) (.branch 25 (.force 25 23 (.clash 2)) (.branch 26 (.force 33 26 (.clash 3)) c84)))))))))

private def c86 : Cert := (.branch 49 (.force 49 17 (.clash 3)) (.branch 50 (.force 35 50 (.clash 3)) (.branch 51 (.force 51 27 (.clash 2)) (.branch 52 (.force 55 52 (.clash 3)) (.branch 53 (.force 55 53 (.clash 4)) (.branch 54 (.force 55 54 (.clash 2)) (.branch 56 (.force 56 47 (.clash 1)) (.branch 58 (.force 35 58 (.clash 2)) (.branch 59 (.force 35 59 (.clash 1)) (.leaf))))))))))

private def c87 : Cert := (.branch 39 (.force 39 27 (.clash 1)) (.branch 40 (.force 40 55 (.clash 3)) (.branch 41 (.force 17 41 (.clash 4)) (.branch 42 (.force 42 35 (.clash 2)) (.branch 43 (.force 47 43 (.clash 5)) (.branch 44 (.force 44 57 (.clash 1)) (.branch 45 (.force 47 45 (.clash 1)) (.branch 46 (.force 47 46 (.clash 2)) (.branch 48 (.force 48 17 (.clash 1)) c86)))))))))

private def c88 : Cert := (.branch 28 (.force 27 28 (.clash 2)) (.branch 29 (.force 27 29 (.clash 1)) (.branch 30 (.force 57 30 (.clash 5)) (.branch 31 (.force 31 55 (.clash 1)) (.branch 32 (.force 32 47 (.clash 2)) (.branch 33 (.force 33 35 (.clash 1)) (.branch 34 (.force 57 34 (.clash 1)) (.branch 37 (.force 17 37 (.clash 2)) (.branch 38 (.force 17 38 (.clash 1)) c87)))))))))

private def c89 : Cert := (.branch 18 (.force 13 18 (.clash 3)) (.branch 19 (.force 19 36 (.clash 1)) (.branch 20 (.force 20 57 (.clash 3)) (.branch 21 (.force 36 21 (.clash 4)) (.branch 22 (.force 36 22 (.clash 3)) (.branch 23 (.force 23 36 (.clash 2)) (.branch 24 (.force 24 17 (.clash 2)) (.branch 25 (.force 25 13 (.clash 5)) (.branch 26 (.force 26 13 (.clash 3)) c88)))))))))

private def c90 : Cert := (.branch 51 (.force 51 19 (.clash 18)) (.branch 52 (.force 52 41 (.clash 1)) (.branch 53 (.force 53 19 (.clash 16)) (.branch 54 (.force 54 41 (.clash 16)) (.branch 55 (.force 55 19 (.clash 31)) (.branch 56 (.force 56 41 (.clash 3)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 41 (.clash 7)) (.branch 59 (.force 59 41 (.clash 18)) (.leaf))))))))))

private def c91 : Cert := (.branch 42 (.force 19 42 (.clash 3)) (.branch 43 (.force 19 43 (.clash 4)) (.branch 44 (.force 19 44 (.clash 5)) (.branch 45 (.force 41 45 (.clash 4)) (.branch 46 (.force 41 46 (.clash 3)) (.branch 47 (.force 41 47 (.clash 5)) (.branch 48 (.force 48 19 (.clash 3)) (.branch 49 (.force 49 19 (.clash 7)) (.branch 50 (.force 50 19 (.clash 1)) c90)))))))))

private def c92 : Cert := (.branch 31 (.force 31 31 (.clash 23)) (.branch 32 (.force 32 37 (.clash 5)) (.branch 33 (.force 33 8 (.clash 31)) (.branch 34 (.force 34 37 (.clash 3)) (.branch 35 (.force 35 37 (.clash 16)) (.branch 36 (.force 19 36 (.clash 1)) (.branch 38 (.force 19 38 (.clash 2)) (.branch 39 (.force 41 39 (.clash 1)) (.branch 40 (.force 41 40 (.clash 2)) c91)))))))))

private def c93 : Cert := (.branch 22 (.force 14 22 (.clash 5)) (.branch 23 (.force 23 37 (.clash 1)) (.branch 24 (.force 24 14 (.clash 5)) (.branch 25 (.force 25 14 (.clash 3)) (.branch 26 (.force 26 19 (.clash 2)) (.branch 27 (.force 27 14 (.clash 16)) (.branch 28 (.force 28 41 (.clash 2)) (.branch 29 (.force 29 14 (.clash 15)) (.branch 30 (.force 30 37 (.clash 15)) c92)))))))))

private def c94 : Cert := (.branch 49 (.force 29 49 (.clash 5)) (.branch 50 (.force 29 50 (.clash 4)) (.branch 52 (.force 29 52 (.clash 2)) (.branch 53 (.force 29 53 (.clash 1)) (.branch 54 (.force 54 30 (.clash 2)) (.branch 55 (.force 59 55 (.clash 4)) (.branch 56 (.force 59 56 (.clash 3)) (.branch 57 (.force 59 57 (.clash 2)) (.branch 58 (.force 59 58 (.clash 1)) (.leaf))))))))))

private def c95 : Cert := (.branch 40 (.force 40 51 (.clash 1)) (.branch 41 (.force 59 41 (.clash 18)) (.branch 42 (.force 42 29 (.clash 3)) (.branch 43 (.force 30 43 (.clash 13)) (.branch 44 (.force 44 59 (.clash 2)) (.branch 45 (.force 45 30 (.clash 1)) (.branch 46 (.force 46 59 (.clash 3)) (.branch 47 (.force 47 59 (.clash 12)) (.branch 48 (.force 29 48 (.clash 3)) c94)))))))))

private def c96 : Cert := (.force 8 29 (.force 29 8 (.force 29 29 (.branch 31 (.force 30 31 (.clash 1)) (.branch 32 (.force 30 32 (.clash 2)) (.branch 33 (.force 51 33 (.clash 5)) (.branch 34 (.force 51 34 (.clash 3)) (.branch 35 (.force 35 59 (.clash 1)) (.branch 36 (.force 36 29 (.clash 12)) (.branch 37 (.force 8 37 (.clash 14)) (.branch 38 (.force 8 38 (.clash 12)) (.branch 39 (.force 39 29 (.clash 2)) c95))))))))))))

private def c97 : Cert := (.branch 51 (.force 51 51 (.clash 29)) (.branch 52 (.force 8 52 (.clash 32)) (.branch 53 (.force 8 53 (.clash 31)) (.branch 54 (.force 8 54 (.clash 33)) (.branch 55 (.force 8 55 (.clash 35)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 58 (.clash 25)) (.branch 59 (.force 8 59 (.clash 29)) (.leaf))))))))))

private def c98 : Cert := (.branch 42 (.force 8 42 (.clash 21)) (.branch 43 (.force 8 43 (.clash 23)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 8 45 (.clash 15)) (.branch 46 (.force 8 46 (.clash 16)) (.branch 47 (.force 8 47 (.clash 17)) (.branch 48 (.force 8 48 (.clash 25)) (.branch 49 (.force 49 49 (.clash 22)) (.branch 50 (.force 8 50 (.clash 24)) c97)))))))))

private def c99 : Cert := (.branch 33 (.force 33 8 (.clash 31)) (.branch 34 (.force 34 34 (.clash 20)) (.branch 35 (.force 35 8 (.clash 27)) (.branch 36 (.force 8 36 (.clash 13)) (.branch 37 (.force 8 37 (.clash 14)) (.branch 38 (.force 8 38 (.clash 12)) (.branch 39 (.force 8 39 (.clash 18)) (.branch 40 (.force 8 40 (.clash 20)) (.branch 41 (.force 8 41 (.clash 19)) c98)))))))))

private def c100 : Cert := (.branch 25 (.force 25 8 (.force 25 25 (.force 34 44 (.clash 1)))) (.branch 26 (.force 8 26 (.force 26 26 (.force 49 56 (.clash 16)))) (.branch 27 (.force 8 27 (.force 57 57 (.clash 17))) (.branch 28 (.force 28 8 (.clash 26)) (.branch 29 c96 (.branch 30 (.force 30 8 (.clash 29)) (.branch 31 (.force 31 31 (.clash 23)) (.branch 32 (.force 32 8 (.clash 24)) c99))))))))

private def c101 : Cert := (.branch 16 (.force 8 16 (.force 16 16 (.force 32 46 (.clash 1)))) (.branch 17 (.force 17 8 (.clash 13)) (.branch 18 (.force 18 18 (.force 8 46 (.clash 16))) (.branch 19 (.force 19 8 (.clash 14)) (.branch 20 (.force 20 8 (.clash 15)) (.branch 21 (.force 21 8 (.clash 16)) (.branch 22 (.force 22 8 (.clash 18)) (.branch 23 (.force 23 8 (.clash 12)) (.branch 24 (.force 24 24 (.clash 15)) c100)))))))))

private def c102 : Cert := (.branch 14 (.force 8 14 (.force 14 8 (.force 14 37 (.branch 15 (.force 37 15 (.clash 4)) (.branch 16 (.force 37 16 (.clash 3)) (.branch 17 (.force 17 37 (.clash 2)) (.branch 18 (.force 37 18 (.clash 1)) (.branch 20 (.force 37 20 (.clash 2)) (.branch 21 (.force 14 21 (.clash 3)) c93))))))))) (.branch 15 (.force 8 15 (.force 15 15 (.force 45 45 (.force 24 16 (.clash 1))))) c101))

private def c103 : Cert := (.branch 12 (.force 8 12 (.force 12 8 (.force 38 38 (.force 8 23 (.force 23 23 (.force 12 38 (.force 31 8 (.branch 13 (.force 13 12 (.clash 1)) (.branch 14 (.force 12 14 (.clash 1)) (.branch 15 (.force 12 15 (.clash 3)) (.branch 16 (.force 16 53 (.clash 5)) c85))))))))))) (.branch 13 (.force 8 13 (.force 13 8 (.force 17 17 (.force 13 36 (.force 36 36 (.force 8 17 (.force 27 36 (.branch 14 (.force 14 13 (.clash 1)) (.branch 15 (.force 36 15 (.clash 1)) (.branch 16 (.force 36 16 (.clash 2)) c89)))))))))) c102))

private def c104 : Cert := (.branch 49 (.force 20 49 (.clash 2)) (.branch 51 (.force 51 34 (.clash 3)) (.branch 52 (.force 52 41 (.clash 1)) (.branch 53 (.force 55 53 (.clash 4)) (.branch 54 (.force 55 54 (.clash 2)) (.branch 56 (.force 55 56 (.clash 1)) (.branch 57 (.force 57 34 (.clash 1)) (.branch 58 (.force 58 42 (.clash 2)) (.branch 59 (.force 59 55 (.clash 4)) (.leaf))))))))))

private def c105 : Cert := (.branch 38 (.force 38 20 (.clash 3)) (.branch 39 (.force 41 39 (.clash 1)) (.branch 40 (.force 41 40 (.clash 2)) (.branch 43 (.force 43 42 (.clash 1)) (.branch 44 (.force 34 44 (.clash 1)) (.branch 45 (.force 45 30 (.clash 1)) (.branch 46 (.force 46 55 (.clash 2)) (.branch 47 (.force 47 42 (.clash 4)) (.branch 48 (.force 20 48 (.clash 1)) c104)))))))))

private def c106 : Cert := (.branch 27 (.force 42 27 (.clash 4)) (.branch 28 (.force 28 41 (.clash 2)) (.branch 29 (.force 42 29 (.clash 3)) (.branch 31 (.force 31 55 (.clash 1)) (.branch 32 (.force 30 32 (.clash 2)) (.branch 33 (.force 42 33 (.clash 1)) (.branch 35 (.force 42 35 (.clash 2)) (.branch 36 (.force 34 36 (.clash 5)) (.branch 37 (.force 37 20 (.clash 2)) c105)))))))))

private def c107 : Cert := (.branch 17 (.force 17 41 (.clash 4)) (.branch 18 (.force 50 18 (.clash 2)) (.branch 19 (.force 50 19 (.clash 1)) (.branch 21 (.force 21 30 (.clash 3)) (.branch 22 (.force 22 50 (.clash 1)) (.branch 23 (.force 50 23 (.clash 3)) (.branch 24 (.force 24 12 (.clash 3)) (.branch 25 (.force 30 25 (.clash 3)) (.branch 26 (.force 26 20 (.clash 1)) c106)))))))))

private def c108 : Cert := (.branch 50 (.force 22 50 (.clash 1)) (.branch 51 (.force 53 51 (.clash 2)) (.branch 52 (.force 53 52 (.clash 1)) (.branch 54 (.force 22 54 (.clash 3)) (.branch 55 (.force 55 53 (.clash 4)) (.branch 56 (.force 22 56 (.clash 4)) (.branch 57 (.force 53 57 (.clash 5)) (.branch 58 (.force 53 58 (.clash 3)) (.branch 59 (.force 53 59 (.clash 4)) (.leaf))))))))))

private def c109 : Cert := (.branch 40 (.force 40 53 (.clash 2)) (.branch 41 (.force 41 22 (.clash 17)) (.branch 42 (.force 42 53 (.clash 17)) (.branch 43 (.force 13 43 (.clash 30)) (.branch 44 (.force 44 53 (.clash 3)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 49 (.clash 6)) (.branch 47 (.force 47 49 (.clash 19)) (.branch 48 (.force 22 48 (.clash 2)) c108)))))))))

private def c110 : Cert := (.branch 31 (.force 31 49 (.clash 3)) (.branch 32 (.force 32 49 (.clash 17)) (.branch 33 (.force 33 49 (.clash 15)) (.branch 34 (.force 34 34 (.clash 20)) (.branch 35 (.force 35 49 (.clash 4)) (.branch 36 (.force 36 22 (.clash 3)) (.branch 37 (.force 37 13 (.clash 6)) (.branch 38 (.force 38 22 (.clash 2)) (.branch 39 (.force 39 13 (.clash 19)) c109)))))))))

private def c111 : Cert := (.branch 21 (.force 49 21 (.clash 2)) (.branch 23 (.force 49 23 (.clash 1)) (.branch 24 (.force 24 13 (.clash 4)) (.branch 25 (.force 25 22 (.clash 1)) (.branch 26 (.force 26 13 (.clash 3)) (.branch 27 (.force 27 13 (.clash 17)) (.branch 28 (.force 28 13 (.clash 15)) (.branch 29 (.force 29 53 (.clash 1)) (.branch 30 (.force 30 13 (.force 30 53 (.force 58 43 (.clash 1)))) c110)))))))))

private def c112 : Cert := (.branch 50 (.force 16 50 (.clash 2)) (.branch 51 (.force 51 27 (.clash 2)) (.branch 52 (.force 52 43 (.clash 3)) (.branch 53 (.force 53 59 (.clash 4)) (.branch 54 (.force 54 32 (.clash 1)) (.branch 55 (.force 59 55 (.clash 4)) (.branch 56 (.force 56 45 (.clash 2)) (.branch 57 (.force 59 57 (.clash 2)) (.branch 58 (.force 59 58 (.clash 1)) (.leaf))))))))))

private def c113 : Cert := (.branch 38 (.force 32 38 (.clash 3)) (.branch 39 (.force 39 27 (.clash 1)) (.branch 40 (.force 43 40 (.clash 3)) (.branch 41 (.force 41 45 (.clash 4)) (.branch 42 (.force 43 42 (.clash 1)) (.branch 44 (.force 44 59 (.clash 2)) (.branch 46 (.force 32 46 (.clash 1)) (.branch 47 (.force 47 45 (.clash 1)) (.branch 49 (.force 16 49 (.clash 1)) c112)))))))))

private def c114 : Cert := (.branch 28 (.force 27 28 (.clash 2)) (.branch 29 (.force 27 29 (.clash 1)) (.branch 30 (.force 45 30 (.clash 1)) (.branch 31 (.force 45 31 (.clash 2)) (.branch 33 (.force 45 33 (.clash 4)) (.branch 34 (.force 34 43 (.clash 2)) (.branch 35 (.force 35 59 (.clash 1)) (.branch 36 (.force 36 16 (.clash 2)) (.branch 37 (.force 37 16 (.clash 3)) c113)))))))))

private def c115 : Cert := (.branch 18 (.force 48 18 (.clash 5)) (.branch 19 (.force 48 19 (.clash 3)) (.branch 20 (.force 20 48 (.clash 1)) (.branch 21 (.force 14 21 (.clash 3)) (.branch 22 (.force 22 48 (.clash 2)) (.branch 23 (.force 23 45 (.clash 3)) (.branch 24 (.force 24 16 (.clash 1)) (.branch 25 (.force 25 14 (.clash 3)) (.branch 26 (.force 26 14 (.clash 4)) c114)))))))))

private def c116 : Cert := (.branch 51 (.force 51 28 (.clash 1)) (.branch 52 (.force 52 39 (.clash 2)) (.branch 53 (.force 47 53 (.clash 21)) (.branch 54 (.force 54 28 (.clash 3)) (.branch 55 (.force 55 33 (.clash 14)) (.branch 56 (.force 56 47 (.clash 1)) (.branch 57 (.force 57 33 (.clash 2)) (.branch 58 (.force 58 47 (.clash 3)) (.branch 59 (.force 47 59 (.clash 12)) (.leaf))))))))))

private def c117 : Cert := (.branch 41 (.force 41 39 (.clash 1)) (.branch 42 (.force 42 33 (.clash 1)) (.branch 43 (.force 43 39 (.clash 4)) (.branch 44 (.force 47 44 (.clash 3)) (.branch 45 (.force 47 45 (.clash 1)) (.branch 46 (.force 47 46 (.clash 2)) (.branch 48 (.force 48 28 (.clash 12)) (.branch 49 (.force 11 49 (.clash 13)) (.branch 50 (.force 11 50 (.clash 12)) c116)))))))))

private def c118 : Cert := (.branch 30 (.force 39 30 (.clash 4)) (.branch 31 (.force 39 31 (.clash 3)) (.branch 32 (.force 32 47 (.clash 2)) (.branch 34 (.force 33 34 (.clash 2)) (.branch 35 (.force 33 35 (.clash 1)) (.branch 36 (.force 28 36 (.clash 3)) (.branch 37 (.force 28 37 (.clash 4)) (.branch 38 (.force 28 38 (.clash 5)) (.branch 40 (.force 28 40 (.clash 1)) c117)))))))))

private def c119 : Cert := (.branch 51 (.force 11 51 (.clash 21)) (.branch 52 (.force 11 52 (.clash 23)) (.branch 53 (.force 11 53 (.clash 22)) (.branch 54 (.force 11 54 (.clash 18)) (.branch 55 (.force 11 55 (.clash 20)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 11 57 (.clash 15)) (.branch 58 (.force 11 58 (.clash 17)) (.branch 59 (.force 11 59 (.clash 16)) (.leaf))))))))))

private def c120 : Cert := (.branch 42 (.force 11 42 (.clash 30)) (.branch 43 (.force 11 43 (.clash 32)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 46 (.clash 26)) (.branch 47 (.force 11 47 (.clash 28)) (.branch 48 (.force 11 48 (.clash 14)) (.branch 49 (.force 11 49 (.clash 13)) (.branch 50 (.force 11 50 (.clash 12)) c119)))))))))

private def c121 : Cert := (.branch 33 (.force 33 11 (.clash 28)) (.branch 34 (.force 34 34 (.clash 20)) (.branch 35 (.force 35 11 (.clash 24)) (.branch 36 (.force 11 36 (.clash 26)) (.branch 37 (.force 37 37 (.clash 19)) (.branch 38 (.force 11 38 (.clash 24)) (.branch 39 (.force 39 39 (.clash 28)) (.branch 40 (.force 11 40 (.clash 35)) (.branch 41 (.force 11 41 (.clash 34)) c120)))))))))

private def c122 : Cert := (.branch 26 (.force 26 26 (.force 26 11 (.force 31 56 (.clash 2)))) (.branch 27 (.force 11 27 (.force 45 45 (.clash 16))) (.branch 28 (.force 11 28 (.force 28 11 (.force 28 28 (.branch 29 (.force 39 29 (.clash 2)) c118)))) (.branch 29 (.force 29 11 (.clash 25)) (.branch 30 (.force 11 30 (.force 30 42 (.clash 12))) (.branch 31 (.force 31 31 (.clash 23)) (.branch 32 (.force 32 11 (.clash 27)) c121)))))))

private def c123 : Cert := (.branch 18 (.force 18 11 (.clash 17)) (.branch 19 (.force 11 19 (.force 56 56 (.clash 18))) (.branch 20 (.force 20 11 (.clash 12)) (.branch 21 (.force 21 11 (.clash 19)) (.branch 22 (.force 22 11 (.clash 13)) (.branch 23 (.force 23 11 (.clash 15)) (.branch 24 (.force 24 24 (.clash 15)) (.branch 25 (.force 25 25 (.force 11 25 (.force 37 44 (.clash 17)))) c122))))))))

private def c124 : Cert := (.branch 14 (.force 11 14 (.force 14 11 (.force 48 48 (.force 11 16 (.force 16 16 (.force 14 48 (.force 59 16 (.branch 15 (.force 48 15 (.clash 2)) (.branch 17 (.force 48 17 (.clash 1)) c115))))))))) (.branch 15 (.force 11 15 (.force 15 15 (.force 15 57 (.force 24 57 (.force 59 58 (.clash 1)))))) (.branch 16 (.force 16 11 (.clash 14)) (.branch 17 (.force 17 17 (.force 11 17 (.force 35 58 (.clash 2)))) c123))))

private def c125 : Cert := (.branch 12 (.force 11 12 (.force 12 11 (.force 50 50 (.force 11 20 (.force 20 20 (.force 12 50 (.force 55 20 (.branch 13 (.force 13 12 (.clash 1)) (.branch 14 (.force 12 14 (.clash 1)) (.branch 15 (.force 12 15 (.clash 3)) (.branch 16 (.force 16 50 (.clash 2)) c107))))))))))) (.branch 13 (.force 11 13 (.force 13 11 (.force 13 49 (.branch 14 (.force 14 13 (.clash 1)) (.branch 15 (.force 49 15 (.clash 5)) (.branch 16 (.force 16 49 (.clash 1)) (.branch 17 (.force 49 17 (.clash 3)) (.branch 18 (.force 13 18 (.clash 3)) (.branch 19 (.force 13 19 (.clash 4)) (.branch 20 (.force 20 49 (.clash 2)) c111)))))))))) c124))

private def c126 : Cert := (.branch 50 (.force 59 50 (.clash 9)) (.branch 51 (.force 59 51 (.clash 8)) (.branch 52 (.force 59 52 (.clash 7)) (.branch 53 (.force 53 59 (.clash 4)) (.branch 54 (.force 59 54 (.clash 5)) (.branch 55 (.force 59 55 (.clash 4)) (.branch 56 (.force 56 47 (.clash 1)) (.branch 57 (.force 59 57 (.clash 2)) (.branch 58 (.force 59 58 (.clash 1)) (.leaf))))))))))

private def c127 : Cert := (.branch 51 (.force 51 12 (.clash 21)) (.branch 52 (.force 52 12 (.clash 22)) (.branch 53 (.force 53 12 (.clash 23)) (.branch 54 (.force 54 12 (.clash 33)) (.branch 55 (.force 55 12 (.clash 34)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 58 (.clash 25)) (.branch 59 (.force 12 59 (.clash 47)) (.leaf))))))))))

private def c128 : Cert := (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 46 (.clash 26)) (.branch 47 (.force 47 12 (.branch 48 (.force 48 12 (.clash 9)) (.branch 49 (.force 59 49 (.clash 10)) c126))) (.branch 48 (.force 48 12 (.clash 9)) (.branch 49 (.force 49 12 (.clash 10)) (.branch 50 (.force 50 12 (.clash 11)) c127)))))))

private def c129 : Cert := (.branch 35 (.force 12 35 (.clash 32)) (.branch 36 (.force 36 12 (.clash 6)) (.branch 37 (.force 37 12 (.clash 7)) (.branch 38 (.force 38 12 (.clash 8)) (.branch 39 (.force 39 12 (.clash 18)) (.branch 40 (.force 40 12 (.clash 19)) (.branch 41 (.force 41 12 (.clash 20)) (.branch 42 (.force 42 12 (.clash 30)) (.branch 43 (.force 43 12 (.clash 31)) c128)))))))))

private def c130 : Cert := (.branch 27 (.force 27 12 (.clash 15)) (.branch 28 (.force 28 12 (.clash 16)) (.branch 29 (.force 29 12 (.clash 17)) (.branch 30 (.force 12 30 (.force 30 34 (.clash 11))) (.branch 31 (.force 31 31 (.clash 23)) (.branch 32 (.force 32 32 (.force 12 32 (.force 35 48 (.clash 5)))) (.branch 33 (.force 12 33 (.clash 31)) (.branch 34 (.force 34 34 (.clash 20)) c129))))))))

private def c131 : Cert := (.branch 18 (.force 12 18 (.clash 9)) (.branch 19 (.force 12 19 (.clash 10)) (.branch 20 (.force 12 20 (.clash 11)) (.branch 21 (.force 12 21 (.clash 6)) (.branch 22 (.force 12 22 (.clash 7)) (.branch 23 (.force 12 23 (.clash 8)) (.branch 24 (.force 24 12 (.clash 3)) (.branch 25 (.force 25 12 (.clash 4)) (.branch 26 (.force 26 12 (.clash 5)) c130)))))))))

private def c132 : Cert := (.branch 51 (.force 51 30 (.clash 8)) (.branch 52 (.force 52 43 (.clash 3)) (.branch 53 (.force 53 13 (.clash 22)) (.branch 54 (.force 54 30 (.clash 2)) (.branch 55 (.force 55 30 (.clash 20)) (.branch 56 (.force 56 43 (.clash 7)) (.branch 57 (.force 57 30 (.clash 5)) (.branch 58 (.force 58 43 (.clash 1)) (.branch 59 (.force 59 43 (.clash 16)) (.leaf))))))))))

private def c133 : Cert := (.branch 41 (.force 43 41 (.clash 5)) (.branch 42 (.force 43 42 (.clash 1)) (.branch 44 (.force 43 44 (.clash 2)) (.branch 45 (.force 45 30 (.clash 1)) (.branch 46 (.force 43 46 (.clash 10)) (.branch 47 (.force 47 43 (.clash 5)) (.branch 48 (.force 48 13 (.clash 10)) (.branch 49 (.force 49 13 (.clash 11)) (.branch 50 (.force 50 13 (.clash 9)) c132)))))))))

private def c134 : Cert := (.branch 32 (.force 30 32 (.clash 2)) (.branch 33 (.force 33 30 (.clash 7)) (.branch 34 (.force 34 43 (.clash 2)) (.branch 35 (.force 30 35 (.clash 9)) (.branch 36 (.force 43 36 (.clash 7)) (.branch 37 (.force 43 37 (.clash 6)) (.branch 38 (.force 38 13 (.clash 7)) (.branch 39 (.force 43 39 (.clash 4)) (.branch 40 (.force 43 40 (.clash 3)) c133)))))))))

private def c135 : Cert := (.branch 51 (.force 51 13 (.clash 23)) (.branch 52 (.force 52 13 (.clash 21)) (.branch 53 (.force 53 13 (.clash 22)) (.branch 54 (.force 54 13 (.clash 34)) (.branch 55 (.force 55 13 (.clash 35)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 58 (.clash 25)) (.branch 59 (.force 59 13 (.clash 46)) (.leaf))))))))))

private def c136 : Cert := (.branch 42 (.force 13 42 (.clash 31)) (.branch 43 (.force 13 43 (.clash 30)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 46 (.clash 26)) (.branch 47 (.force 13 47 (.clash 35)) (.branch 48 (.force 48 13 (.clash 10)) (.branch 49 (.force 49 13 (.clash 11)) (.branch 50 (.force 50 13 (.clash 9)) c135)))))))))

private def c137 : Cert := (.branch 33 (.force 33 13 (.force 56 56 (.clash 18))) (.branch 34 (.force 34 34 (.clash 20)) (.branch 35 (.force 35 35 (.force 13 35 (.force 47 36 (.clash 8)))) (.branch 36 (.force 36 13 (.clash 8)) (.branch 37 (.force 37 13 (.clash 6)) (.branch 38 (.force 38 13 (.clash 7)) (.branch 39 (.force 39 13 (.clash 19)) (.branch 40 (.force 40 13 (.clash 20)) (.branch 41 (.force 41 13 (.clash 18)) c136)))))))))

private def c138 : Cert := (.branch 25 (.force 25 13 (.clash 5)) (.branch 26 (.force 26 13 (.clash 3)) (.branch 27 (.force 27 13 (.clash 17)) (.branch 28 (.force 28 13 (.clash 15)) (.branch 29 (.force 29 13 (.clash 16)) (.branch 30 (.force 30 13 (.branch 31 (.force 30 31 (.clash 1)) c134)) (.branch 31 (.force 31 31 (.clash 23)) (.branch 32 (.force 32 32 (.force 13 32 (.force 44 48 (.clash 7)))) c137))))))))

private def c139 : Cert := (.branch 16 (.force 13 16 (.clash 7)) (.branch 17 (.force 13 17 (.clash 8)) (.branch 18 (.force 13 18 (.clash 3)) (.branch 19 (.force 13 19 (.clash 4)) (.branch 20 (.force 13 20 (.clash 5)) (.branch 21 (.force 13 21 (.clash 9)) (.branch 22 (.force 13 22 (.clash 11)) (.branch 23 (.force 13 23 (.clash 10)) (.branch 24 (.force 24 13 (.clash 4)) c138)))))))))

private def c140 : Cert := (.branch 50 (.force 50 14 (.clash 10)) (.branch 51 (.force 55 51 (.clash 5)) (.branch 52 (.force 55 52 (.clash 3)) (.branch 53 (.force 55 53 (.clash 4)) (.branch 54 (.force 55 54 (.clash 2)) (.branch 56 (.force 55 56 (.clash 1)) (.branch 57 (.force 57 33 (.clash 2)) (.branch 58 (.force 55 58 (.clash 7)) (.branch 59 (.force 59 55 (.clash 4)) (.leaf))))))))))

private def c141 : Cert := (.branch 41 (.force 41 14 (.clash 19)) (.branch 42 (.force 42 33 (.clash 1)) (.branch 43 (.force 43 33 (.clash 23)) (.branch 44 (.force 44 55 (.clash 10)) (.branch 45 (.force 45 33 (.clash 4)) (.branch 46 (.force 46 55 (.clash 2)) (.branch 47 (.force 47 55 (.clash 17)) (.branch 48 (.force 55 48 (.clash 10)) (.branch 49 (.force 55 49 (.clash 9)) c140)))))))))

private def c142 : Cert := (.branch 51 (.force 51 14 (.clash 22)) (.branch 52 (.force 52 14 (.clash 23)) (.branch 53 (.force 53 14 (.clash 21)) (.branch 54 (.force 14 54 (.clash 34)) (.branch 55 (.force 55 14 (.clash 33)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 58 (.clash 25)) (.branch 59 (.force 14 59 (.clash 32)) (.leaf))))))))))

private def c143 : Cert := (.branch 42 (.force 42 14 (.clash 31)) (.branch 43 (.force 43 14 (.clash 32)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 46 (.clash 26)) (.branch 47 (.force 14 47 (.clash 44)) (.branch 48 (.force 48 14 (.clash 11)) (.branch 49 (.force 49 14 (.clash 9)) (.branch 50 (.force 50 14 (.clash 10)) c142)))))))))

private def c144 : Cert := (.branch 33 (.force 14 33 (.branch 34 (.force 33 34 (.clash 2)) (.branch 35 (.force 33 35 (.clash 1)) (.branch 36 (.force 36 14 (.clash 7)) (.branch 37 (.force 37 14 (.clash 8)) (.branch 38 (.force 38 14 (.clash 6)) (.branch 39 (.force 39 33 (.clash 11)) (.branch 40 (.force 40 55 (.clash 3)) c141)))))))) (.branch 34 (.force 34 34 (.clash 20)) (.branch 35 (.force 35 14 (.force 54 35 (.clash 6))) (.branch 36 (.force 36 14 (.clash 7)) (.branch 37 (.force 37 14 (.clash 8)) (.branch 38 (.force 38 14 (.clash 6)) (.branch 39 (.force 39 14 (.clash 20)) (.branch 40 (.force 40 14 (.clash 18)) (.branch 41 (.force 41 14 (.clash 19)) c143)))))))))

private def c145 : Cert := (.branch 25 (.force 25 14 (.clash 3)) (.branch 26 (.force 26 14 (.clash 4)) (.branch 27 (.force 27 14 (.clash 16)) (.branch 28 (.force 28 14 (.clash 17)) (.branch 29 (.force 29 14 (.clash 15)) (.branch 30 (.force 30 14 (.force 44 44 (.clash 21))) (.branch 31 (.force 31 31 (.clash 23)) (.branch 32 (.force 32 32 (.force 14 32 (.force 59 48 (.clash 11)))) c144))))))))

private def c146 : Cert := (.branch 16 (.force 14 16 (.clash 11)) (.branch 17 (.force 14 17 (.clash 10)) (.branch 18 (.force 14 18 (.clash 6)) (.branch 19 (.force 14 19 (.clash 8)) (.branch 20 (.force 14 20 (.clash 7)) (.branch 21 (.force 14 21 (.clash 3)) (.branch 22 (.force 14 22 (.clash 5)) (.branch 23 (.force 14 23 (.clash 4)) (.branch 24 (.force 24 14 (.clash 5)) c145)))))))))

private def c147 : Cert := (.branch 51 (.force 51 24 (.clash 9)) (.branch 52 (.force 52 15 (.clash 17)) (.branch 53 (.force 53 15 (.clash 20)) (.branch 54 (.force 54 24 (.clash 10)) (.branch 55 (.force 55 24 (.clash 22)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 24 (.clash 11)) (.branch 58 (.force 58 24 (.clash 23)) (.branch 59 (.force 59 24 (.clash 35)) (.leaf))))))))))

private def c148 : Cert := (.branch 42 (.force 42 24 (.clash 7)) (.branch 43 (.force 43 24 (.clash 19)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 24 (.clash 8)) (.branch 46 (.force 46 24 (.clash 20)) (.branch 47 (.force 47 24 (.clash 32)) (.branch 48 (.force 48 15 (.clash 2)) (.branch 49 (.force 49 15 (.clash 5)) (.branch 50 (.force 50 15 (.clash 8)) c147)))))))))

private def c149 : Cert := (.branch 33 (.force 33 24 (.clash 5)) (.branch 34 (.force 15 34 (.clash 10)) (.branch 35 (.force 15 35 (.clash 11)) (.branch 36 (.force 36 15 (.clash 1)) (.branch 37 (.force 37 15 (.clash 4)) (.branch 38 (.force 38 15 (.clash 11)) (.branch 39 (.force 39 24 (.clash 6)) (.branch 40 (.force 40 15 (.clash 16)) (.branch 41 (.force 41 15 (.clash 23)) c148)))))))))

private def c150 : Cert := (.branch 23 (.force 24 23 (.clash 11)) (.branch 25 (.force 15 25 (.clash 1)) (.branch 26 (.force 15 26 (.clash 2)) (.branch 27 (.force 15 27 (.clash 3)) (.branch 28 (.force 15 28 (.clash 4)) (.branch 29 (.force 15 29 (.clash 5)) (.branch 30 (.force 30 24 (.clash 4)) (.branch 31 (.force 15 31 (.clash 7)) (.branch 32 (.force 15 32 (.clash 8)) c149)))))))))

private def c151 : Cert := (.branch 51 (.force 16 51 (.clash 3)) (.branch 52 (.force 16 52 (.clash 4)) (.branch 53 (.force 16 53 (.clash 5)) (.branch 54 (.force 54 32 (.clash 1)) (.branch 55 (.force 16 55 (.clash 7)) (.branch 56 (.force 56 45 (.clash 2)) (.branch 57 (.force 57 32 (.clash 3)) (.branch 58 (.force 58 45 (.clash 5)) (.branch 59 (.force 59 48 (.clash 11)) (.leaf))))))))))

private def c152 : Cert := (.branch 40 (.force 40 48 (.clash 6)) (.branch 41 (.force 41 45 (.clash 4)) (.branch 42 (.force 42 32 (.clash 9)) (.branch 43 (.force 43 45 (.clash 11)) (.branch 44 (.force 44 48 (.clash 7)) (.branch 46 (.force 32 46 (.clash 1)) (.branch 47 (.force 47 45 (.clash 1)) (.branch 49 (.force 16 49 (.clash 1)) (.branch 50 (.force 16 50 (.clash 2)) c151)))))))))

private def c153 : Cert := (.branch 30 (.force 45 30 (.clash 1)) (.branch 31 (.force 45 31 (.clash 2)) (.branch 33 (.force 45 33 (.clash 4)) (.branch 34 (.force 45 34 (.clash 5)) (.branch 35 (.force 45 35 (.clash 3)) (.branch 36 (.force 36 16 (.clash 2)) (.branch 37 (.force 37 16 (.clash 3)) (.branch 38 (.force 32 38 (.clash 3)) (.branch 39 (.force 39 32 (.clash 5)) c152)))))))))

private def c154 : Cert := (.branch 21 (.force 21 32 (.clash 4)) (.branch 22 (.force 22 48 (.clash 2)) (.branch 23 (.force 23 45 (.clash 3)) (.branch 24 (.force 24 16 (.clash 1)) (.branch 25 (.force 45 25 (.clash 6)) (.branch 26 (.force 45 26 (.clash 7)) (.branch 27 (.force 45 27 (.clash 11)) (.branch 28 (.force 45 28 (.clash 9)) (.branch 29 (.force 29 48 (.clash 3)) c153)))))))))

private def c155 : Cert := (.branch 50 (.force 35 50 (.clash 3)) (.branch 51 (.force 51 35 (.clash 4)) (.branch 52 (.force 52 36 (.clash 9)) (.branch 53 (.force 53 57 (.clash 5)) (.branch 54 (.force 54 35 (.clash 6)) (.branch 55 (.force 55 57 (.clash 8)) (.branch 56 (.force 35 56 (.clash 6)) (.branch 58 (.force 35 58 (.clash 2)) (.branch 59 (.force 35 59 (.clash 1)) (.leaf))))))))))

private def c156 : Cert := (.branch 41 (.force 17 41 (.clash 4)) (.branch 42 (.force 42 35 (.clash 2)) (.branch 43 (.force 43 36 (.clash 7)) (.branch 44 (.force 44 57 (.clash 1)) (.branch 45 (.force 45 35 (.clash 3)) (.branch 46 (.force 46 57 (.clash 4)) (.branch 47 (.force 47 36 (.clash 8)) (.branch 48 (.force 48 17 (.clash 1)) (.branch 49 (.force 49 17 (.clash 3)) c155)))))))))

private def c157 : Cert := (.branch 30 (.force 57 30 (.clash 5)) (.branch 31 (.force 57 31 (.clash 4)) (.branch 32 (.force 57 32 (.clash 3)) (.branch 33 (.force 33 35 (.clash 1)) (.branch 34 (.force 57 34 (.clash 1)) (.branch 37 (.force 17 37 (.clash 2)) (.branch 38 (.force 17 38 (.clash 1)) (.branch 39 (.force 17 39 (.clash 3)) (.branch 40 (.force 17 40 (.clash 5)) c156)))))))))

private def c158 : Cert := (.branch 21 (.force 36 21 (.clash 4)) (.branch 22 (.force 36 22 (.clash 3)) (.branch 23 (.force 23 36 (.clash 2)) (.branch 24 (.force 24 17 (.clash 2)) (.branch 25 (.force 25 17 (.clash 6)) (.branch 26 (.force 57 26 (.clash 9)) (.branch 27 (.force 27 35 (.clash 8)) (.branch 28 (.force 28 36 (.clash 3)) (.branch 29 (.force 57 29 (.clash 6)) c157)))))))))

private def c159 : Cert := (.branch 50 (.force 50 18 (.clash 2)) (.branch 51 (.force 51 26 (.clash 10)) (.branch 52 (.force 52 46 (.clash 6)) (.branch 53 (.force 53 56 (.clash 7)) (.branch 54 (.force 46 54 (.clash 1)) (.branch 55 (.force 55 56 (.clash 1)) (.branch 57 (.force 46 57 (.clash 4)) (.branch 58 (.force 58 46 (.clash 4)) (.branch 59 (.force 46 59 (.clash 3)) (.leaf))))))))))

private def c160 : Cert := (.branch 40 (.force 56 40 (.clash 4)) (.branch 41 (.force 41 46 (.clash 3)) (.branch 42 (.force 42 26 (.clash 6)) (.branch 43 (.force 56 43 (.clash 7)) (.branch 44 (.force 56 44 (.clash 6)) (.branch 45 (.force 56 45 (.clash 2)) (.branch 47 (.force 56 47 (.clash 1)) (.branch 48 (.force 48 18 (.clash 5)) (.branch 49 (.force 46 49 (.clash 6)) c159)))))))))

private def c161 : Cert := (.branch 31 (.force 31 56 (.clash 2)) (.branch 32 (.force 32 46 (.clash 1)) (.branch 33 (.force 18 33 (.clash 3)) (.branch 34 (.force 18 34 (.clash 4)) (.branch 35 (.force 18 35 (.clash 5)) (.branch 36 (.force 56 36 (.clash 10)) (.branch 37 (.force 37 18 (.clash 1)) (.branch 38 (.force 38 18 (.clash 4)) (.branch 39 (.force 56 39 (.clash 5)) c160)))))))))

private def c162 : Cert := (.branch 21 (.force 21 26 (.clash 1)) (.branch 22 (.force 22 56 (.clash 4)) (.branch 23 (.force 23 46 (.clash 5)) (.branch 24 (.force 18 24 (.clash 1)) (.branch 25 (.force 18 25 (.clash 2)) (.branch 27 (.force 27 26 (.clash 4)) (.branch 28 (.force 18 28 (.clash 8)) (.branch 29 (.force 18 29 (.clash 7)) (.branch 30 (.force 30 26 (.clash 5)) c161)))))))))

private def c163 : Cert := (.branch 51 (.force 51 19 (.clash 18)) (.branch 52 (.force 52 37 (.clash 10)) (.branch 53 (.force 53 19 (.clash 16)) (.branch 54 (.force 54 37 (.clash 21)) (.branch 55 (.force 55 19 (.clash 31)) (.branch 56 (.force 56 37 (.clash 11)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 37 (.clash 9)) (.branch 59 (.force 59 37 (.clash 22)) (.leaf))))))))))

private def c164 : Cert := (.branch 42 (.force 19 42 (.clash 3)) (.branch 43 (.force 19 43 (.clash 4)) (.branch 44 (.force 19 44 (.clash 5)) (.branch 45 (.force 19 45 (.clash 9)) (.branch 46 (.force 19 46 (.clash 11)) (.branch 47 (.force 47 37 (.clash 7)) (.branch 48 (.force 48 19 (.clash 3)) (.branch 49 (.force 49 19 (.clash 7)) (.branch 50 (.force 50 19 (.clash 1)) c163)))))))))

private def c165 : Cert := (.branch 32 (.force 32 37 (.clash 5)) (.branch 33 (.force 33 19 (.force 19 33 (.force 57 34 (.clash 1)))) (.branch 34 (.force 34 37 (.clash 3)) (.branch 35 (.force 35 37 (.clash 16)) (.branch 36 (.force 19 36 (.clash 1)) (.branch 38 (.force 19 38 (.clash 2)) (.branch 39 (.force 19 39 (.clash 6)) (.branch 40 (.force 19 40 (.clash 7)) (.branch 41 (.force 19 41 (.clash 8)) c164)))))))))

private def c166 : Cert := (.branch 23 (.force 23 37 (.clash 1)) (.branch 24 (.force 24 19 (.clash 6)) (.branch 25 (.force 25 19 (.clash 11)) (.branch 26 (.force 26 19 (.clash 2)) (.branch 27 (.force 27 19 (.clash 21)) (.branch 28 (.force 28 37 (.clash 4)) (.branch 29 (.force 29 19 (.clash 20)) (.branch 30 (.force 30 37 (.clash 15)) (.branch 31 (.force 31 31 (.clash 23)) c165)))))))))

private def c167 : Cert := (.branch 51 (.force 51 34 (.clash 3)) (.branch 52 (.force 52 42 (.clash 5)) (.branch 53 (.force 20 53 (.clash 7)) (.branch 54 (.force 54 34 (.clash 7)) (.branch 55 (.force 55 50 (.clash 11)) (.branch 56 (.force 56 42 (.clash 8)) (.branch 57 (.force 57 34 (.clash 1)) (.branch 58 (.force 58 42 (.clash 2)) (.branch 59 (.force 20 59 (.clash 5)) (.leaf))))))))))

private def c168 : Cert := (.branch 40 (.force 40 50 (.clash 8)) (.branch 41 (.force 41 42 (.clash 11)) (.branch 43 (.force 43 42 (.clash 1)) (.branch 44 (.force 34 44 (.clash 1)) (.branch 45 (.force 45 34 (.clash 5)) (.branch 46 (.force 46 50 (.clash 7)) (.branch 47 (.force 47 42 (.clash 4)) (.branch 48 (.force 20 48 (.clash 1)) (.branch 49 (.force 20 49 (.clash 2)) c167)))))))))

private def c169 : Cert := (.branch 30 (.force 30 34 (.clash 11)) (.branch 31 (.force 31 50 (.clash 5)) (.branch 32 (.force 42 32 (.clash 9)) (.branch 33 (.force 42 33 (.clash 1)) (.branch 35 (.force 42 35 (.clash 2)) (.branch 36 (.force 34 36 (.clash 5)) (.branch 37 (.force 37 20 (.clash 2)) (.branch 38 (.force 38 20 (.clash 3)) (.branch 39 (.force 39 34 (.clash 9)) c168)))))))))

private def c170 : Cert := (.force 20 20 (.force 42 42 (.force 20 42 (.branch 21 (.force 50 21 (.clash 5)) (.branch 22 (.force 22 50 (.clash 1)) (.branch 23 (.force 50 23 (.clash 3)) (.branch 24 (.force 42 24 (.clash 7)) (.branch 25 (.force 42 25 (.clash 8)) (.branch 26 (.force 26 20 (.clash 1)) (.branch 27 (.force 42 27 (.clash 4)) (.branch 28 (.force 42 28 (.clash 5)) (.branch 29 (.force 42 29 (.clash 3)) c169))))))))))))

private def c171 : Cert := (.branch 50 (.force 50 21 (.clash 5)) (.branch 51 (.force 44 51 (.clash 4)) (.branch 52 (.force 52 44 (.clash 4)) (.branch 53 (.force 44 53 (.clash 3)) (.branch 54 (.force 54 25 (.clash 9)) (.branch 55 (.force 55 58 (.clash 7)) (.branch 56 (.force 56 44 (.clash 6)) (.branch 57 (.force 44 57 (.clash 1)) (.branch 59 (.force 59 58 (.clash 1)) (.leaf))))))))))

private def c172 : Cert := (.branch 40 (.force 58 40 (.clash 6)) (.branch 41 (.force 58 41 (.clash 7)) (.branch 42 (.force 58 42 (.clash 2)) (.branch 43 (.force 58 43 (.clash 1)) (.branch 45 (.force 58 45 (.clash 5)) (.branch 46 (.force 58 46 (.clash 4)) (.branch 47 (.force 47 44 (.clash 3)) (.branch 48 (.force 44 48 (.clash 7)) (.branch 49 (.force 49 21 (.clash 2)) c171)))))))))

private def c173 : Cert := (.branch 31 (.force 21 31 (.clash 5)) (.branch 32 (.force 21 32 (.clash 4)) (.branch 33 (.force 33 25 (.clash 4)) (.branch 34 (.force 34 44 (.clash 1)) (.branch 35 (.force 35 58 (.clash 2)) (.branch 36 (.force 36 21 (.clash 4)) (.branch 37 (.force 58 37 (.clash 9)) (.branch 38 (.force 38 21 (.clash 1)) (.branch 39 (.force 39 25 (.clash 7)) c172)))))))))

private def c174 : Cert := (.force 21 21 (.force 58 58 (.force 21 58 (.branch 22 (.force 25 22 (.clash 1)) (.branch 23 (.force 25 23 (.clash 2)) (.branch 24 (.force 21 24 (.clash 2)) (.branch 26 (.force 21 26 (.clash 1)) (.branch 27 (.force 27 25 (.clash 5)) (.branch 28 (.force 28 44 (.clash 8)) (.branch 29 (.force 29 58 (.clash 6)) (.branch 30 (.force 30 25 (.clash 3)) c173)))))))))))

private def c175 : Cert := (.branch 51 (.force 22 51 (.clash 9)) (.branch 52 (.force 22 52 (.clash 10)) (.branch 53 (.force 22 53 (.clash 11)) (.branch 54 (.force 22 54 (.clash 3)) (.branch 55 (.force 22 55 (.clash 5)) (.branch 56 (.force 22 56 (.clash 4)) (.branch 57 (.force 22 57 (.clash 6)) (.branch 58 (.force 22 58 (.clash 8)) (.branch 59 (.force 22 59 (.clash 7)) (.leaf))))))))))

private def c176 : Cert := (.branch 41 (.force 41 22 (.clash 17)) (.branch 42 (.force 42 49 (.clash 18)) (.branch 43 (.force 43 22 (.clash 34)) (.branch 44 (.force 44 49 (.clash 8)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 49 (.clash 6)) (.branch 47 (.force 47 49 (.clash 19)) (.branch 48 (.force 22 48 (.clash 2)) (.branch 50 (.force 22 50 (.clash 1)) c175)))))))))

private def c177 : Cert := (.branch 32 (.force 32 49 (.clash 17)) (.branch 33 (.force 33 49 (.clash 15)) (.branch 34 (.force 34 34 (.clash 20)) (.branch 35 (.force 35 49 (.clash 4)) (.branch 36 (.force 36 22 (.clash 3)) (.branch 37 (.force 37 22 (.clash 10)) (.branch 38 (.force 38 22 (.clash 2)) (.branch 39 (.force 39 22 (.clash 21)) (.branch 40 (.force 40 49 (.clash 7)) c176)))))))))

private def c178 : Cert := (.force 22 22 (.branch 23 (.force 49 23 (.clash 1)) (.branch 24 (.force 24 22 (.clash 9)) (.branch 25 (.force 25 22 (.clash 1)) (.branch 26 (.force 26 22 (.clash 8)) (.branch 27 (.force 27 22 (.clash 18)) (.branch 28 (.force 28 22 (.clash 23)) (.branch 29 (.force 29 49 (.clash 5)) (.branch 30 (.force 22 30 (.force 30 31 (.clash 1))) (.branch 31 (.force 31 49 (.clash 3)) c177))))))))))

private def c179 : Cert := (.branch 50 (.force 50 23 (.clash 3)) (.branch 51 (.force 51 31 (.clash 6)) (.branch 52 (.force 31 52 (.clash 6)) (.branch 53 (.force 31 53 (.clash 8)) (.branch 55 (.force 31 55 (.clash 1)) (.branch 56 (.force 31 56 (.clash 2)) (.branch 57 (.force 57 31 (.clash 4)) (.branch 58 (.force 58 38 (.clash 10)) (.branch 59 (.force 59 54 (.clash 5)) (.leaf))))))))))

private def c180 : Cert := (.branch 41 (.force 41 38 (.clash 7)) (.branch 42 (.force 23 42 (.clash 6)) (.branch 43 (.force 43 38 (.clash 8)) (.branch 44 (.force 23 44 (.clash 7)) (.branch 45 (.force 45 31 (.clash 2)) (.branch 46 (.force 46 54 (.clash 1)) (.branch 47 (.force 23 47 (.clash 4)) (.branch 48 (.force 31 48 (.clash 4)) (.branch 49 (.force 49 23 (.clash 1)) c179)))))))))

private def c181 : Cert := (.branch 30 (.force 30 31 (.clash 1)) (.branch 32 (.force 54 32 (.clash 1)) (.branch 33 (.force 54 33 (.clash 8)) (.branch 34 (.force 34 38 (.clash 4)) (.branch 35 (.force 54 35 (.clash 6)) (.branch 36 (.force 23 36 (.clash 2)) (.branch 37 (.force 23 37 (.clash 1)) (.branch 39 (.force 39 31 (.clash 3)) (.branch 40 (.force 40 54 (.clash 4)) c180)))))))))

private def c182 : Cert := (.branch 50 (.force 53 50 (.clash 10)) (.branch 51 (.force 53 51 (.clash 2)) (.branch 52 (.force 53 52 (.clash 1)) (.branch 54 (.force 54 27 (.clash 5)) (.branch 55 (.force 55 53 (.clash 4)) (.branch 56 (.force 56 41 (.clash 3)) (.branch 57 (.force 53 57 (.clash 5)) (.branch 58 (.force 53 58 (.clash 3)) (.branch 59 (.force 53 59 (.clash 4)) (.leaf))))))))))

private def c183 : Cert := (.branch 51 (.force 51 27 (.clash 2)) (.branch 52 (.force 52 27 (.clash 29)) (.branch 53 (.force 53 27 (.clash 41)) (.branch 54 (.force 54 27 (.clash 5)) (.branch 55 (.force 55 27 (.clash 17)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 27 (.clash 8)) (.branch 58 (.force 58 27 (.clash 20)) (.branch 59 (.force 59 27 (.clash 32)) (.leaf))))))))))

private def c184 : Cert := (.branch 42 (.force 42 27 (.clash 4)) (.branch 43 (.force 43 27 (.clash 16)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 27 (.clash 11)) (.branch 46 (.force 46 27 (.clash 23)) (.branch 47 (.force 47 27 (.clash 35)) (.branch 48 (.force 48 27 (.clash 14)) (.branch 49 (.force 49 49 (.clash 22)) (.branch 50 (.force 50 50 (.clash 34)) c183)))))))))

private def c185 : Cert := (.branch 40 (.force 40 27 (.clash 28)) (.branch 41 (.force 27 41 (.branch 42 (.force 42 27 (.clash 4)) (.branch 43 (.force 43 41 (.clash 5)) (.branch 44 (.force 44 53 (.clash 3)) (.branch 45 (.force 41 45 (.clash 4)) (.branch 46 (.force 41 46 (.clash 3)) (.branch 47 (.force 41 47 (.clash 5)) (.branch 48 (.force 53 48 (.clash 9)) (.branch 49 (.force 53 49 (.clash 11)) c182))))))))) c184))

private def c186 : Cert := (.branch 31 (.force 27 31 (.clash 9)) (.branch 32 (.force 27 32 (.clash 11)) (.branch 33 (.force 27 33 (.clash 7)) (.branch 34 (.force 27 34 (.clash 6)) (.branch 35 (.force 27 35 (.clash 8)) (.branch 36 (.force 36 27 (.clash 13)) (.branch 37 (.force 37 37 (.clash 19)) (.branch 38 (.force 38 38 (.clash 31)) (.branch 39 (.force 39 27 (.clash 1)) c185)))))))))

private def c187 : Cert := (.branch 51 (.force 51 28 (.clash 1)) (.branch 52 (.force 52 39 (.clash 2)) (.branch 53 (.force 53 39 (.clash 29)) (.branch 54 (.force 54 28 (.clash 3)) (.branch 55 (.force 55 28 (.clash 16)) (.branch 56 (.force 56 39 (.clash 5)) (.branch 57 (.force 57 28 (.clash 7)) (.branch 58 (.force 58 39 (.clash 8)) (.branch 59 (.force 59 39 (.clash 20)) (.leaf))))))))))

private def c188 : Cert := (.branch 42 (.force 42 28 (.clash 5)) (.branch 43 (.force 43 39 (.clash 4)) (.branch 44 (.force 28 44 (.clash 8)) (.branch 45 (.force 45 28 (.clash 9)) (.branch 46 (.force 28 46 (.clash 9)) (.branch 47 (.force 47 39 (.clash 11)) (.branch 48 (.force 48 28 (.clash 12)) (.branch 49 (.force 49 49 (.clash 22)) (.branch 50 (.force 50 39 (.clash 14)) c187)))))))))

private def c189 : Cert := (.branch 32 (.force 39 32 (.clash 5)) (.branch 33 (.force 39 33 (.clash 11)) (.branch 34 (.force 39 34 (.clash 9)) (.branch 35 (.force 39 35 (.clash 10)) (.branch 36 (.force 28 36 (.clash 3)) (.branch 37 (.force 28 37 (.clash 4)) (.branch 38 (.force 28 38 (.clash 5)) (.branch 40 (.force 28 40 (.clash 1)) (.branch 41 (.force 41 39 (.clash 1)) c188)))))))))

private def c190 : Cert := (.branch 50 (.force 29 50 (.clash 4)) (.branch 52 (.force 29 52 (.clash 2)) (.branch 53 (.force 29 53 (.clash 1)) (.branch 54 (.force 54 29 (.clash 4)) (.branch 55 (.force 55 51 (.clash 5)) (.branch 56 (.force 29 56 (.clash 11)) (.branch 57 (.force 57 29 (.clash 6)) (.branch 58 (.force 29 58 (.clash 6)) (.branch 59 (.force 29 59 (.clash 8)) (.leaf))))))))))

private def c191 : Cert := (.branch 41 (.force 41 51 (.clash 28)) (.branch 42 (.force 42 29 (.clash 3)) (.branch 43 (.force 43 29 (.clash 17)) (.branch 44 (.force 44 51 (.clash 4)) (.branch 45 (.force 45 29 (.clash 10)) (.branch 46 (.force 46 51 (.clash 11)) (.branch 47 (.force 47 51 (.clash 23)) (.branch 48 (.force 29 48 (.clash 3)) (.branch 49 (.force 29 49 (.clash 5)) c190)))))))))

private def c192 : Cert := (.branch 32 (.force 51 32 (.clash 7)) (.branch 33 (.force 51 33 (.clash 5)) (.branch 34 (.force 51 34 (.clash 3)) (.branch 35 (.force 51 35 (.clash 4)) (.branch 36 (.force 36 29 (.clash 12)) (.branch 37 (.force 37 37 (.clash 19)) (.branch 38 (.force 38 51 (.clash 13)) (.branch 39 (.force 39 29 (.clash 2)) (.branch 40 (.force 40 51 (.clash 1)) c191)))))))))

private def c193 : Cert := (.branch 51 (.force 51 30 (.clash 8)) (.branch 52 (.force 52 30 (.clash 26)) (.branch 53 (.force 53 30 (.clash 44)) (.branch 54 (.force 54 30 (.clash 2)) (.branch 55 (.force 55 30 (.clash 20)) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 30 (.clash 5)) (.branch 58 (.force 58 30 (.clash 14)) (.branch 59 (.force 59 30 (.clash 29)) (.leaf))))))))))

private def c194 : Cert := (.branch 42 (.force 42 30 (.clash 11)) (.branch 43 (.force 30 43 (.clash 13)) (.branch 44 (.force 30 44 (.clash 14)) (.branch 45 (.force 45 30 (.clash 1)) (.branch 46 (.force 46 30 (.clash 16)) (.branch 47 (.force 30 47 (.clash 21)) (.branch 48 (.force 48 30 (.clash 17)) (.branch 49 (.force 49 49 (.clash 22)) (.branch 50 (.force 50 50 (.clash 34)) c193)))))))))

private def c195 : Cert := (.branch 33 (.force 33 30 (.clash 7)) (.branch 34 (.force 30 34 (.clash 11)) (.branch 35 (.force 30 35 (.clash 9)) (.branch 36 (.force 30 36 (.clash 16)) (.branch 37 (.force 30 37 (.clash 15)) (.branch 38 (.force 30 38 (.clash 17)) (.branch 39 (.force 39 30 (.clash 4)) (.branch 40 (.force 30 40 (.clash 18)) (.branch 41 (.force 30 41 (.clash 20)) c194)))))))))

private def c196 : Cert := (.branch 51 (.force 51 33 (.clash 5)) (.branch 52 (.force 33 52 (.clash 21)) (.branch 53 (.force 33 53 (.clash 23)) (.branch 54 (.force 54 33 (.clash 8)) (.branch 55 (.force 55 33 (.clash 14)) (.branch 56 (.force 33 56 (.clash 13)) (.branch 57 (.force 57 33 (.clash 2)) (.branch 58 (.force 58 33 (.clash 17)) (.branch 59 (.force 33 59 (.clash 18)) (.leaf))))))))))

private def c197 : Cert := (.branch 42 (.force 42 33 (.clash 1)) (.branch 43 (.force 43 33 (.clash 23)) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 33 (.clash 4)) (.branch 46 (.force 46 33 (.clash 13)) (.branch 47 (.force 47 33 (.clash 28)) (.branch 48 (.force 33 48 (.clash 17)) (.branch 49 (.force 33 49 (.clash 15)) (.branch 50 (.force 33 50 (.clash 16)) c196)))))))))

private def c198 : Cert := (.branch 50 (.force 40 50 (.clash 8)) (.branch 51 (.force 40 51 (.clash 1)) (.branch 53 (.force 53 52 (.clash 1)) (.branch 54 (.force 40 54 (.clash 4)) (.branch 55 (.force 55 52 (.clash 3)) (.branch 56 (.force 56 40 (.clash 4)) (.branch 57 (.force 40 57 (.clash 11)) (.branch 58 (.force 58 40 (.clash 6)) (.branch 59 (.force 59 52 (.clash 7)) (.leaf))))))))))

private def c199 : Cert := (.force 40 40 (.branch 41 (.force 52 41 (.clash 1)) (.branch 42 (.force 52 42 (.clash 5)) (.branch 43 (.force 52 43 (.clash 3)) (.branch 44 (.force 52 44 (.clash 4)) (.branch 45 (.force 52 45 (.clash 8)) (.branch 46 (.force 52 46 (.clash 6)) (.branch 47 (.force 52 47 (.clash 7)) (.branch 48 (.force 40 48 (.clash 6)) (.branch 49 (.force 40 49 (.clash 7)) c198))))))))))

private def c200 : Cert := (.branch 51 (.force 41 51 (.clash 28)) (.branch 52 (.force 52 41 (.clash 1)) (.branch 53 (.force 53 41 (.clash 27)) (.branch 54 (.force 54 41 (.clash 16)) (.branch 55 (.force 41 55 (.clash 34)) (.branch 56 (.force 56 41 (.clash 3)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 41 (.clash 7)) (.branch 59 (.force 59 41 (.clash 18)) (.leaf))))))))))

private def c201 : Cert := (.branch 42 (.force 41 42 (.clash 11)) (.branch 43 (.force 43 41 (.clash 5)) (.branch 44 (.force 41 44 (.clash 10)) (.branch 45 (.force 41 45 (.clash 4)) (.branch 46 (.force 41 46 (.clash 3)) (.branch 47 (.force 41 47 (.clash 5)) (.branch 48 (.force 48 41 (.clash 25)) (.branch 49 (.force 49 49 (.clash 22)) (.branch 50 (.force 50 41 (.clash 12)) c200)))))))))

private def c202 : Cert := (.branch 51 (.force 51 51 (.clash 29)) (.branch 52 (.force 52 43 (.clash 3)) (.branch 53 (.force 53 43 (.clash 31)) (.branch 54 (.force 54 43 (.clash 12)) (.branch 55 (.force 55 43 (.clash 40)) (.branch 56 (.force 56 43 (.clash 7)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 43 (.clash 1)) (.branch 59 (.force 59 43 (.clash 16)) (.leaf))))))))))

private def c203 : Cert := (.branch 51 (.force 47 51 (.clash 23)) (.branch 52 (.force 52 47 (.clash 7)) (.branch 53 (.force 47 53 (.clash 21)) (.branch 54 (.force 47 54 (.clash 16)) (.branch 55 (.force 47 55 (.clash 17)) (.branch 56 (.force 56 47 (.clash 1)) (.branch 57 (.force 47 57 (.clash 13)) (.branch 58 (.force 58 47 (.clash 3)) (.branch 59 (.force 47 59 (.clash 12)) (.leaf))))))))))

private def c204 : Cert := (.branch 54 (.force 54 54 (.clash 38)) (.branch 55 (.branch 56 (.force 55 56 (.clash 1)) (.branch 57 (.force 55 57 (.clash 8)) (.branch 58 (.force 55 58 (.clash 7)) (.branch 59 (.force 59 55 (.clash 4)) (.leaf))))) (.branch 56 (.force 56 56 (.clash 18)) (.branch 57 (.force 57 57 (.clash 17)) (.branch 58 (.force 58 58 (.clash 25)) (.branch 59 (.leaf) (.leaf)))))))

private def c205 : Cert := (.branch 50 (.force 50 50 (.clash 34)) (.branch 51 (.force 51 51 (.clash 29)) (.branch 52 (.force 52 52 (.clash 40)) (.branch 53 (.branch 54 (.force 53 54 (.clash 8)) (.branch 55 (.force 55 53 (.clash 4)) (.branch 56 (.force 53 56 (.clash 7)) (.branch 57 (.force 53 57 (.clash 5)) (.branch 58 (.force 53 58 (.clash 3)) (.branch 59 (.force 53 59 (.clash 4)) (.leaf))))))) c204))))

private def c206 : Cert := (.branch 43 (.branch 44 (.force 43 44 (.clash 2)) (.branch 45 (.force 43 45 (.clash 11)) (.branch 46 (.force 43 46 (.clash 10)) (.branch 47 (.force 47 43 (.clash 5)) (.branch 48 (.force 48 43 (.clash 27)) (.branch 49 (.force 49 49 (.clash 22)) (.branch 50 (.force 50 43 (.clash 18)) c202))))))) (.branch 44 (.force 44 44 (.clash 21)) (.branch 45 (.force 45 45 (.clash 16)) (.branch 46 (.force 46 46 (.clash 26)) (.branch 47 (.branch 48 (.force 47 48 (.clash 20)) (.branch 49 (.force 47 49 (.clash 19)) (.branch 50 (.force 50 47 (.clash 16)) c203))) (.branch 48 (.force 48 48 (.clash 45)) (.branch 49 (.force 49 49 (.clash 22)) c205)))))))

private def c207 : Cert := (.branch 34 (.force 34 34 (.clash 20)) (.branch 35 (.force 35 35 (.force 36 35 (.clash 17))) (.branch 36 (.force 36 36 (.force 57 57 (.clash 17))) (.branch 37 (.force 37 37 (.clash 19)) (.branch 38 (.force 38 38 (.clash 31)) (.branch 39 (.force 39 39 (.clash 28)) (.branch 40 c199 (.branch 41 c201 (.branch 42 (.force 42 42 (.force 50 42 (.clash 20))) c206)))))))))

private def c208 : Cert := (.branch 33 (.branch 34 (.force 33 34 (.clash 2)) (.branch 35 (.force 33 35 (.clash 1)) (.branch 36 (.force 36 33 (.clash 16)) (.branch 37 (.force 37 37 (.clash 19)) (.branch 38 (.force 38 38 (.clash 31)) (.branch 39 (.force 39 33 (.clash 11)) (.branch 40 (.force 40 33 (.clash 25)) (.branch 41 (.force 33 41 (.force 41 46 (.clash 3))) c197)))))))) c207)

private def c209 : Cert := (.branch 28 (.force 28 28 (.branch 29 (.force 39 29 (.clash 2)) (.branch 30 (.force 39 30 (.clash 4)) (.branch 31 (.force 39 31 (.clash 3)) c189)))) (.branch 29 (.force 29 29 (.branch 30 (.force 30 29 (.clash 8)) (.branch 31 (.force 51 31 (.clash 6)) c192))) (.branch 30 (.branch 31 (.force 30 31 (.clash 1)) (.branch 32 (.force 30 32 (.clash 2)) c195)) (.branch 31 (.force 31 31 (.clash 23)) (.branch 32 (.force 32 32 (.force 48 32 (.clash 16))) c208)))))

private def c210 : Cert := (.branch 23 (.force 23 23 (.force 54 54 (.force 23 54 (.branch 24 (.force 54 24 (.clash 10)) (.branch 25 (.force 25 23 (.clash 2)) (.branch 26 (.force 26 23 (.clash 6)) (.branch 27 (.force 54 27 (.clash 5)) (.branch 28 (.force 54 28 (.clash 3)) (.branch 29 (.force 54 29 (.clash 4)) c181))))))))) (.branch 24 (.force 24 24 (.clash 15)) (.branch 25 (.force 25 25 (.force 44 44 (.clash 21))) (.branch 26 (.force 26 26 (.force 56 56 (.clash 18))) (.branch 27 (.branch 28 (.force 27 28 (.clash 2)) (.branch 29 (.force 27 29 (.clash 1)) (.branch 30 (.force 30 27 (.clash 7)) c186))) c209)))))

private def c211 : Cert := (.branch 18 (.force 18 18 (.force 46 18 (.force 46 46 (.branch 19 (.force 26 19 (.clash 2)) (.branch 20 (.force 26 20 (.clash 1)) c162))))) (.branch 19 (.force 19 19 (.branch 20 (.force 37 20 (.clash 2)) (.branch 21 (.force 37 21 (.clash 11)) (.branch 22 (.force 37 22 (.clash 10)) c166)))) (.branch 20 c170 (.branch 21 c174 (.branch 22 c178 c210)))))

private def c212 : Cert := (.branch 16 (.force 16 16 (.force 32 16 (.force 32 32 (.branch 17 (.force 48 17 (.clash 1)) (.branch 18 (.force 48 18 (.clash 5)) (.branch 19 (.force 48 19 (.clash 3)) (.branch 20 (.force 20 48 (.clash 1)) c154))))))) (.branch 17 (.force 17 17 (.force 35 17 (.force 35 35 (.branch 18 (.force 18 35 (.clash 5)) (.branch 19 (.force 19 36 (.clash 1)) (.branch 20 (.force 20 57 (.clash 3)) c158)))))) c211))

private def c213 : Cert := (.branch 14 (.branch 15 (.force 14 15 (.clash 9)) c146) (.branch 15 (.force 15 15 (.branch 16 (.force 24 16 (.clash 1)) (.branch 17 (.force 24 17 (.clash 2)) (.branch 18 (.force 18 24 (.clash 1)) (.branch 19 (.force 24 19 (.clash 6)) (.branch 20 (.force 24 20 (.clash 8)) (.branch 21 (.force 21 24 (.clash 2)) (.branch 22 (.force 24 22 (.clash 9)) c150)))))))) c212))

private def c214 : Cert := (.branch 10 (.force 10 10 (.clash 7)) (.branch 11 c125 (.branch 12 (.branch 13 (.force 13 12 (.clash 1)) (.branch 14 (.force 12 14 (.clash 1)) (.branch 15 (.force 12 15 (.clash 3)) (.branch 16 (.force 12 16 (.clash 5)) (.branch 17 (.force 12 17 (.clash 4)) c131))))) (.branch 13 (.branch 14 (.force 14 13 (.clash 1)) (.branch 15 (.force 13 15 (.clash 6)) c139)) c213))))

private def c215 : Cert := (.branch 5 (.force 5 5 (.branch 6 (.force 6 5 (.clash 2)) c68)) (.branch 6 (.force 6 6 (.clash 4)) (.branch 7 (.force 7 7 (.branch 8 (.force 10 8 (.clash 1)) (.branch 9 (.force 7 9 (.clash 1)) (.branch 11 (.force 11 10 (.clash 1)) c81)))) (.branch 8 (.branch 9 (.force 8 9 (.clash 4)) (.branch 10 (.force 10 8 (.clash 1)) (.branch 11 (.force 11 8 (.clash 3)) c103))) (.branch 9 (.force 9 9 (.clash 5)) c214)))))

private def c216 : Cert := (.branch 3 (.branch 4 (.force 3 4 (.clash 2)) (.branch 5 (.force 3 5 (.clash 1)) (.branch 6 (.force 6 3 (.clash 1)) (.branch 7 (.force 7 3 (.clash 4)) (.branch 8 c25 (.branch 9 (.force 9 3 (.clash 2)) (.branch 10 (.force 10 3 (.clash 5)) (.branch 11 (.force 3 11 (.clash 8)) (.branch 12 c30 c46))))))))) (.branch 4 (.force 4 4 (.branch 5 (.force 6 5 (.clash 2)) (.branch 7 (.force 4 7 (.clash 1)) (.branch 8 (.force 8 6 (.clash 1)) (.branch 9 (.force 9 4 (.clash 1)) (.branch 10 (.force 10 6 (.clash 2)) (.branch 11 (.force 11 6 (.clash 5)) (.branch 12 (.force 4 12 (.force 6 12 (.force 25 4 (.force 25 36 (.force 54 32 (.clash 1)))))) c56)))))))) c215))

private def root : Cert := (.branch 1 (.force 1 1 (.branch 3 (.force 1 3 (.force 2 3 (.force 3 1 (.force 3 2 (.force 9 6 (.force 6 1 (.force 9 2 (.force 9 1 (.branch 12 c0 (.branch 13 (.force 13 1 (.clash 12)) (.branch 14 (.force 14 2 (.clash 12)) c5))))))))))) c19)) (.branch 2 (.force 2 2 (.clash 1)) c216))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem certified : check root 1 0 = true := by
  decide +kernel

theorem classified (P : I → Prop) (one : P 0) (closed : ∀ i j, P i → P j → P (times i j)) :
    ∃ b ∈ masks, ∀ j, has b j = true ↔ P j := by
  apply sound P closed root 1 0 certified
  · intro j hj
    have hz : j = 0 := by
      change Nat.testBit (2^0) j.val = true at hj
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
      exact Fin.ext hj.symm
    exact hz.symm ▸ one
  · simp [has]
end FiveInterval

namespace FiveInterval

-- Each packed entry gives the images of 0 through 4, three bits per image.
def actionAt (i : I) (k : Fin 5) : Fin 5 :=
  ⟨(((([18056, 10440, 13576, 14416, 17104, 5904, 17496, 6296, 8984, 9824, 12960, 5344, 14465, 17601, 9985, 17937, 2257, 12561, 10265, 16537, 1305, 13345, 1697, 8417, 17986, 6338, 13058, 14346, 16586, 1802, 16922, 2138, 4378, 5666, 12386, 738, 10307, 17027, 5379, 17419, 2187, 8459, 6163, 16467, 787, 8739, 1123, 4259, 13380, 5764, 8900, 9740, 12428, 1228, 12820, 1620, 4308, 5148, 8284, 668] : List Nat).getD i.val 0) >>> (3 * k.val)) % 8) % 5, Nat.mod_lt _ (by decide)⟩

def inverseIx (i : I) : I :=
  ⟨(([0, 2, 1, 3, 6, 9, 4, 10, 8, 5, 7, 11, 12, 13, 14, 24, 48, 36, 26, 37, 50, 25, 49, 38, 15, 21, 18, 27, 39, 51, 30, 54, 45, 33, 42, 57, 17, 19, 23, 28, 52, 41, 34, 43, 58, 32, 56, 47, 16, 22, 20, 29, 40, 53, 31, 55, 46, 35, 44, 59] : List Nat).getD i.val 0) % 60, Nat.mod_lt _ (by decide)⟩

def sqFirst (i : I) : I :=
  ⟨(([0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] : List Nat).getD i.val 0) % 60, Nat.mod_lt _ (by decide)⟩

def sqSecond (i : I) : I :=
  ⟨(([0, 2, 1, 4, 6, 9, 4, 10, 7, 5, 7, 9, 58, 15, 46, 24, 45, 57, 56, 37, 34, 44, 49, 31, 15, 58, 46, 28, 39, 51, 48, 38, 16, 20, 50, 17, 35, 19, 54, 28, 52, 40, 20, 21, 25, 48, 18, 26, 32, 22, 42, 29, 40, 51, 23, 38, 26, 36, 21, 17] : List Nat).getD i.val 0) % 60, Nat.mod_lt _ (by decide)⟩

theorem zeroOK : ∀ k, actionAt 0 k = k := by decide +kernel

theorem invOK : ∀ (i : I) (k : Fin 5), actionAt (inverseIx i) (actionAt i k) = k ∧
    actionAt i (actionAt (inverseIx i) k) = k := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem distinct : ∀ i j : I, (∀ k, actionAt i k = actionAt j k) → i = j := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem timesOK : ∀ i j : I, ∀ k, actionAt (times i j) k = actionAt i (actionAt j k) := by
  decide +kernel

theorem squares (i : I) : ∃ j k, times (times j j) (times k k) = i := by
  have h : ∀ a : I, times (times (sqFirst a) (sqFirst a)) (times (sqSecond a) (sqSecond a)) = a := by
    decide +kernel
  exact ⟨_, _, h i⟩

end FiveInterval

namespace FiveInterval

def bits (m : Nat) := (List.finRange 60).filter (fun i => has m i)
def supers (m : Nat) := masks.filter (fun b => decide (∀ i : I, has m i = true → has b i = true))
def factors (n : Nat) := (List.range 61).filter (fun k => decide (k ∣ n))

set_option maxHeartbeats 4000000 in
theorem tabulated : ∀ m ∈ masks, m ≠ 1 →
    (supers m).length ≤ (factors (60 / (bits m).length)).length := by
  decide +kernel

theorem bits_one : (bits 1).length = 1 := by decide +kernel

end FiveInterval

namespace FiveInterval

def perm (i : I) : Equiv.Perm (Fin 5) :=
  ⟨actionAt i, actionAt (inverseIx i), fun k => (invOK i k).1, fun k => (invOK i k).2⟩

theorem perm_times (i j : I) : perm (times i j) = perm i * perm j :=
  Equiv.ext (timesOK i j)

def elem (i : I) : alternatingGroup (Fin 5) :=
  ⟨perm i, by
    obtain ⟨j, k, h⟩ := squares i
    rw [← h, perm_times, perm_times, perm_times, Equiv.Perm.mem_alternatingGroup]
    simp only [map_mul, map_pow, ← pow_two, Int.units_sq, one_mul]⟩

theorem elem_bij : Function.Bijective elem := by
  apply (Fintype.bijective_iff_injective_and_card elem).mpr
  constructor
  · intro i j h
    exact distinct i j (fun k => congrArg (fun g : alternatingGroup (Fin 5) => g.val k) h)
  · rw [Fintype.card_fin, card_alternatingGroup, Fintype.card_fin]
    rfl

variable {G : Type} [Group G] [Finite G]

theorem interval (e : G ≃* alternatingGroup (Fin 5)) (H : Subgroup G) (hne : H ≠ ⊥) :
    Nat.card {U : Subgroup G // H ≤ U} ≤ (factors H.index).length := by
  let u : I ≃ G := (Equiv.ofBijective elem elem_bij).trans e.symm.toEquiv
  have hu : u 0 = 1 := by
    change e.symm (elem 0) = 1
    have h : elem 0 = 1 := Subtype.ext (Equiv.ext zeroOK)
    rw [h, map_one]
  have hm : ∀ i j, u (times i j) = u i * u j := by
    intro i j
    change e.symm (elem (times i j)) = e.symm (elem i) * e.symm (elem j)
    rw [← map_mul]
    exact congrArg e.symm (Subtype.ext (perm_times i j))
  have enc (U : Subgroup G) : ∃ b ∈ masks, ∀ j, has b j = true ↔ u j ∈ U := by
    apply classified (fun j => u j ∈ U)
    · rw [hu]
      exact U.one_mem
    · intro i j hi hj
      rw [hm]
      exact U.mul_mem hi hj
  obtain ⟨m, hmem, matchH⟩ := enc H
  have size : (bits m).length = Nat.card H := by
    let v : ↥(bits m).toFinset ≃ H := u.subtypeEquiv (by
      intro i
      change i ∈ (bits m).toFinset ↔ u i ∈ H
      simp [bits, matchH])
    rw [← Nat.card_congr v, Nat.card_eq_fintype_card, Fintype.card_coe,
      bits, List.toFinset_card_of_nodup ((List.nodup_finRange 60).filter _)]
  have hne1 : m ≠ 1 := by
    intro hh
    rw [hh, bits_one] at size
    exact hne (Subgroup.card_eq_one.mp size.symm)
  have hi : 60 / (bits m).length = H.index := by
    have hg : Nat.card G = 60 := by rw [← Nat.card_congr u]; simp [I]
    rw [size, ← hg, ← H.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
  have bound := tabulated m hmem hne1
  rw [hi] at bound
  have sup (U : {U : Subgroup G // H ≤ U}) :
      ∃ b : ↥(supers m).toFinset, ∀ j, has b.val j = true ↔ u j ∈ U.val := by
    obtain ⟨b, hb, matchU⟩ := enc U.val
    refine ⟨⟨b, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hb, decide_eq_true ?_⟩)⟩, matchU⟩
    exact fun j hj => (matchU j).mpr (U.property ((matchH j).mp hj))
  choose f hf using sup
  have inj : Function.Injective f := by
    intro U V h
    apply Subtype.ext
    ext x
    obtain ⟨j, rfl⟩ := u.surjective x
    rw [← hf U j, ← hf V j, h]
  have hc := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := ↥(supers m).toFinset), Fintype.card_coe] at hc
  exact hc.trans ((List.toFinset_card_le _).trans bound)

theorem witness (n : ℕ) [NeZero n] : ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = n ∧
    (factors n).length ≤ Nat.card (Subgroup Γ) := by
  let C := Multiplicative (ZMod n)
  have hc : Nat.card C = n := by
    change Nat.card (ZMod n) = n
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card n
  refine ⟨C, inferInstance, hc, ?_⟩
  let f : ↥(factors n).toFinset → Subgroup C := fun d => (powMonoidHom d.val : C →* C).ker
  have order (d : ↥(factors n).toFinset) : Nat.card (f d) = d.val := by
    have hd : d.val ∣ n := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp d.property)).2
    unfold f
    rw [IsCyclic.card_powMonoidHom_ker, hc, Nat.gcd_eq_right hd]
  have inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    rw [← order i, ← order j, h]
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := ↥(factors n).toFinset), Fintype.card_coe,
    factors, List.toFinset_card_of_nodup (List.nodup_range.filter _)] at h
  exact h

end FiveInterval

theorem OMA.solution : OMA.R_mo_242299_R2_H2_R1_H1_R1.H1 := by
  intro G _ _ H hu _ hn _ hs _
  have hnc : ¬ IsMulCommutative G := by
    intro h
    apply hn
    constructor
    intro x hx g
    rw [isMulCommutative_iff.mp h g x, mul_inv_cancel_right]
    exact hx
  have : Nontrivial G := by
    by_contra! h
    exact hnc (isMulCommutative_iff.mpr fun _ _ => Subsingleton.elim _ _)
  have : IsSimpleGroup G := { eq_bot_or_eq_top_of_normal := hs }
  obtain ⟨e⟩ := Erdos1160SimpleGroupsLe300.identify hnc hu
  have hne : H ≠ ⊥ := by
    rintro rfl
    exact hn inferInstance
  have : NeZero H.index := ⟨Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨Γ, inst, hΓ, hsub⟩ := FiveInterval.witness H.index
  exact ⟨Γ, inst, hΓ, (FiveInterval.interval e H hne).trans hsub⟩
