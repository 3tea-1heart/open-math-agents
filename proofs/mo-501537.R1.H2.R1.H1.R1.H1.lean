import OMAReductions.R_mo_501537_R1_H2_R1_H1_R1

open Subgroup MulAction

namespace Mo501537Small

/-- Sign of any involution equals `(-1) ^ (|support| / 2)`. -/
private lemma sign_involution_support {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ k : ℕ, ∀ σ : Equiv.Perm α, σ.support.card = k → (∀ x, σ (σ x) = x) →
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (k / 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro σ hk hinv
    by_cases h0 : σ.support = ∅
    · have h1 : σ = 1 := Equiv.Perm.support_eq_empty_iff.mp h0
      have hk0 : k = 0 := by rw [← hk, h0, Finset.card_empty]
      rw [h1, hk0, map_one]; rfl
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hab : σ a ≠ a := Equiv.Perm.mem_support.mp ha
      let b : α := σ a
      have hba : σ b = a := hinv a
      have hb : b ∈ σ.support := Equiv.Perm.mem_support.mpr (by rw [hba]; exact hab.symm)
      let τ : Equiv.Perm α := Equiv.swap a b * σ
      have hτa : τ a = a := by simp [τ, b]
      have hτb : τ b = b := by simp [τ, hba]
      have hτother : ∀ x, x ≠ a → x ≠ b → τ x = σ x := by
        intro x hxa hxb
        have hsxa : σ x ≠ a := fun h => hxb (by rw [← hinv x, h])
        have hsxb : σ x ≠ b := fun h => hxa (by rw [← hinv x, h, hba])
        simp [τ, Equiv.swap_apply_of_ne_of_ne hsxa hsxb]
      have hτinv : ∀ x, τ (τ x) = x := by
        intro x
        by_cases hxa : x = a
        · subst hxa; simp [hτa]
        · by_cases hxb : x = b
          · subst hxb; simp [hτb]
          · have hsxa : σ x ≠ a := fun h => hxb (by rw [← hinv x, h])
            have hsxb : σ x ≠ b := fun h => hxa (by rw [← hinv x, h, hba])
            rw [hτother x hxa hxb, hτother (σ x) hsxa hsxb, hinv x]
      have hsupp : τ.support = (σ.support.erase a).erase b := by
        ext x
        simp only [Equiv.Perm.mem_support, Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [hτa]
        · by_cases hxb : x = b
          · subst hxb; simp [hτb]
          · simp [hτother x hxa hxb, hxa, hxb]
      have hba_mem : b ∈ σ.support.erase a := Finset.mem_erase.mpr ⟨hab, hb⟩
      have hcard : τ.support.card + 2 = k := by
        rw [hsupp, Finset.card_erase_of_mem hba_mem, Finset.card_erase_of_mem ha, hk]
        have h2 : 2 ≤ σ.support.card := by
          have hpair : ({a, b} : Finset α) ⊆ σ.support := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact ha; exact hb
          calc 2 = ({a, b} : Finset α).card := (Finset.card_pair hab.symm).symm
            _ ≤ σ.support.card := Finset.card_le_card hpair
        omega
      have hσ : σ = Equiv.swap a b * τ := by
        simp [τ, ← mul_assoc, Equiv.swap_mul_self]
      have hIH := ih τ.support.card (by omega) τ rfl hτinv
      rw [hσ, map_mul, Equiv.Perm.sign_swap hab.symm, hIH]
      have hdiv : k / 2 = τ.support.card / 2 + 1 := by omega
      rw [hdiv, pow_succ']

/-- A finite nonabelian simple group cannot have prime-power order. -/
private lemma not_card_prime_pow (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ ∀ a b : G, a * b = b * a) (p k : ℕ) (hp : p.Prime) (hcard : Nat.card G = p ^ k) :
    False := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hna fun a b => Subsingleton.elim _ _
  have hlt : ⊥ < Subgroup.center G := (IsPGroup.of_card hcard).bot_lt_center
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with hbot | htop
  · exact hlt.ne' hbot
  · refine hna fun a b => ?_
    have hb : b ∈ Subgroup.center G := htop ▸ Subgroup.mem_top b
    exact Subgroup.mem_center_iff.mp hb a

/-- A finite nonabelian simple group cannot have order `≡ 2 (mod 4)`. -/
private lemma not_card_mod_four_eq_two (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ ∀ a b : G, a * b = b * a) (hmod : Nat.card G % 4 = 2) : False := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  have h2dvd : 2 ∣ Nat.card G := by omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 h2dvd
  have hg2 : g * g = 1 := by rw [← sq, ← hg, pow_orderOf_eq_one]
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; norm_num at hg
  let φ : G →* Equiv.Perm G := MulAction.toPermHom G G
  have hinv : ∀ x : G, φ g (φ g x) = x := fun x => by
    change g * (g * x) = x
    rw [← mul_assoc, hg2, one_mul]
  have hfp : ∀ x : G, φ g x ≠ x := fun x h => by
    change g * x = x at h
    exact hg1 (mul_right_cancel (h.trans (one_mul x).symm))
  have hsupp : (φ g).support = Finset.univ := by
    ext x; simp [Equiv.Perm.mem_support, hfp x]
  have hsign : Equiv.Perm.sign (φ g) = -1 := by
    rw [sign_involution_support (Fintype.card G) (φ g) (by rw [hsupp, Finset.card_univ]) hinv]
    have hodd : Odd (Fintype.card G / 2) := by
      rw [← Nat.card_eq_fintype_card]
      exact ⟨Nat.card G / 4, by omega⟩
    exact hodd.neg_one_pow
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have hker_ne_top : ψ.ker ≠ ⊤ := by
    intro htop
    have hgker : g ∈ ψ.ker := htop ▸ Subgroup.mem_top g
    rw [MonoidHom.mem_ker] at hgker
    change Equiv.Perm.sign (φ g) = 1 at hgker
    rw [hsign] at hgker
    exact absurd hgker (by decide)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
  · have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
    exact hna fun a b => hinj (by rw [map_mul, map_mul, mul_comm])
  · exact hker_ne_top htop

/-- Any nontrivial action of a finite nonabelian simple group `G` on a finite type `α` embeds
`G` into `alternatingGroup α`. -/
private lemma simple_nonabelian_embeds_alt (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ ∀ a b : G, a * b = b * a) {α : Type*} [Fintype α] [DecidableEq α] [MulAction G α]
    (hnt : ∃ (g : G) (x : α), g • x ≠ x) :
    ∃ f : G →* alternatingGroup α, Function.Injective f := by
  let φ : G →* Equiv.Perm α := MulAction.toPermHom G α
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, x, hgx⟩ := hnt
    have hg : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    rw [MonoidHom.mem_ker] at hg
    have hgx' : φ g x = x := by rw [hg]; rfl
    exact hgx hgx'
  have hφ_inj : Function.Injective φ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance with hbot | htop
    · exact (MonoidHom.ker_eq_bot_iff φ).mp hbot
    · exact absurd htop hker_ne_top
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso
      have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact hna fun a b => hinj (by rw [map_mul, map_mul, mul_comm])
    · exact htop
  have hmem : ∀ g : G, φ g ∈ alternatingGroup α := fun g => by
    rw [Equiv.Perm.mem_alternatingGroup]
    have hg : g ∈ ψ.ker := hψ_top ▸ Subgroup.mem_top g
    exact MonoidHom.mem_ker.mp hg
  refine ⟨φ.codRestrict (alternatingGroup α) hmem, fun a b hab => ?_⟩
  exact hφ_inj (congrArg Subtype.val hab)

/-- Divisibility consequence of `simple_nonabelian_embeds_alt`. -/
private lemma two_mul_card_dvd_factorial_of_action (G : Type) [Group G] [Finite G]
    [IsSimpleGroup G] (hna : ¬ ∀ a b : G, a * b = b * a) {α : Type*} [Fintype α] [DecidableEq α]
    [MulAction G α] [Nontrivial α] (hnt : ∃ (g : G) (x : α), g • x ≠ x) :
    2 * Nat.card G ∣ (Fintype.card α).factorial := by
  obtain ⟨f, hf⟩ := simple_nonabelian_embeds_alt G hna hnt
  have hdvd : Nat.card G ∣ Nat.card (alternatingGroup α) := by
    have heq : Nat.card G = Nat.card f.range :=
      Nat.card_congr (Equiv.ofInjective f hf)
    rw [heq]
    exact Subgroup.card_subgroup_dvd_card f.range
  have h2 := mul_dvd_mul_left 2 hdvd
  rw [two_mul_nat_card_alternatingGroup, Nat.card_eq_fintype_card (α := Equiv.Perm α),
    Fintype.card_perm] at h2
  exact h2

/-- Sylow constraints for every prime dividing `|G|` when `G` is finite nonabelian simple. -/
private lemma sylow_constraints (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ ∀ a b : G, a * b = b * a) (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ Nat.card G) :
    ∃ k : ℕ, k = Nat.card (Sylow p G) ∧ 1 < k ∧ k % p = 1 ∧
      k ∣ Nat.card G / p ^ (Nat.card G).factorization p ∧
      2 * Nat.card G ∣ k.factorial := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  let P : Sylow p G := Classical.arbitrary (Sylow p G)
  have hgt1 : 1 < Nat.card (Sylow p G) := by
    by_contra hle
    push Not at hle
    haveI : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hle
    have hnorm : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) hnorm with hbot | htop
    · exact P.ne_bot_of_dvd_card hpdvd hbot
    · have hcardG : Nat.card G = p ^ (Nat.card G).factorization p := by
        rw [← P.card_eq_multiplicity, htop, Subgroup.card_top]
      exact not_card_prime_pow G hna p _ hp hcardG
  have hmod : Nat.card (Sylow p G) % p = 1 := by
    have hm := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hm
    exact hm
  have hdvd : Nat.card (Sylow p G) ∣ Nat.card G / p ^ (Nat.card G).factorization p := by
    have hidx : P.index = Nat.card G / p ^ (Nat.card G).factorization p := by
      have hmul := P.1.card_mul_index
      rw [P.card_eq_multiplicity] at hmul
      have hpos : 0 < p ^ (Nat.card G).factorization p := pow_pos hp.pos _
      exact Nat.eq_div_of_mul_eq_right hpos.ne' hmul
    rw [← hidx]
    exact P.card_dvd_index
  haveI : Nontrivial (Sylow p G) := Finite.one_lt_card_iff_nontrivial.mp hgt1
  have hact : ∃ (g : G) (Q : Sylow p G), g • Q ≠ Q := by
    obtain ⟨Q₁, Q₂, hne⟩ := exists_pair_ne (Sylow p G)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q₁ Q₂
    exact ⟨g, Q₁, by rw [hg]; exact hne.symm⟩
  have hfac := two_mul_card_dvd_factorial_of_action G hna hact
  rw [← Nat.card_eq_fintype_card] at hfac
  exact ⟨Nat.card (Sylow p G), rfl, hgt1, hmod, hdvd, hfac⟩

/-- Computable modular factorial `k! % m`. -/
private def factMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => ((k + 1) * factMod m k) % m

private lemma factMod_eq (m : ℕ) : ∀ k : ℕ, factMod m k = k.factorial % m
  | 0 => rfl
  | k + 1 => by
    simp only [factMod, Nat.factorial_succ, factMod_eq m k, Nat.mul_mod_mod]

/-- Computable prime-power multiplicity `v_p(n)` bounded by `fuel`. -/
private def multAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if p ≤ 1 ∨ n = 0 ∨ n % p ≠ 0 then 0 else 1 + multAux p fuel (n / p)

private lemma multAux_eq (p : ℕ) (hp : p.Prime) :
    ∀ fuel n : ℕ, n ≤ fuel → n ≠ 0 → multAux p fuel n = n.factorization p
  | 0, n, hle, hne => absurd (Nat.le_zero.mp hle) hne
  | fuel + 1, n, hle, hne => by
    unfold multAux
    by_cases hdvd : p ∣ n
    · have hmod : n % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hcond : ¬ (p ≤ 1 ∨ n = 0 ∨ n % p ≠ 0) := by
        push Not; exact ⟨hp.one_lt, hne, hmod⟩
      rw [if_neg hcond]
      obtain ⟨m, rfl⟩ := hdvd
      have hm0 : m ≠ 0 := fun h => hne (by simp [h])
      have hdiv : p * m / p = m := Nat.mul_div_right m hp.pos
      have hmle : m ≤ fuel := by
        have h2 : 2 ≤ p := hp.two_le
        have : 2 * m ≤ p * m := Nat.mul_le_mul_right m h2
        omega
      rw [hdiv, multAux_eq p hp fuel m hmle hm0,
        Nat.factorization_mul hp.ne_zero hm0, Finsupp.add_apply,
        hp.factorization_self, add_comm]
    · have hmod : n % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      rw [if_pos (Or.inr (Or.inr hmod))]
      exact (Nat.factorization_eq_zero_of_not_dvd hdvd).symm

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun d => decide (d < 2 ∨ p % d ≠ 0)

private lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_cases h2 : d < 2
  · exact Or.inl h2
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private def isPrimePowB (n : ℕ) : Bool :=
  (List.range (n + 1)).any fun p =>
    isPrimeB p && (List.range (n + 1)).any fun k => decide (p ^ k = n)

private def sylowOkB (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n % 4 ≠ 2) && !isPrimePowB n &&
  (List.range (n + 1)).all fun p =>
    !(isPrimeB p && decide (n % p = 0)) ||
    let m := n / p ^ multAux p n n
    (List.range (m + 1)).any fun k =>
      decide (1 < k) && decide (k % p = 1) && decide (m % k = 0) &&
      decide (factMod (2 * n) k = 0)

private lemma sylowOkB_only_56_60 :
    ∀ n ∈ List.range 101, sylowOkB n = true → n = 56 ∨ n = 60 := by
  decide +kernel

private lemma card_eq_56_or_60 (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (h100 : Nat.card G ≤ 100) (hna : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card G = 56 ∨ Nat.card G = 60 := by
  let n := Nat.card G
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hle1 : Nat.card G ≤ 1 := by omega
    haveI : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hle1
    exact hna fun a b => Subsingleton.elim _ _
  have hmod4 : n % 4 ≠ 2 := not_card_mod_four_eq_two G hna
  have hok : sylowOkB n = true := by
    simp only [sylowOkB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, List.any_eq_true]
    refine ⟨⟨⟨hn2, hmod4⟩, ?_⟩, ?_⟩
    · rw [isPrimePowB, List.any_eq_false]
      intro p _
      rw [Bool.not_eq_true, Bool.and_eq_false_iff]
      by_cases hpr : p.Prime
      · right
        rw [List.any_eq_false]
        intro k _ hpk
        rw [decide_eq_true_eq] at hpk
        exact not_card_prime_pow G hna p k hpr hpk.symm
      · left
        by_contra hpb
        simp only [Bool.not_eq_false] at hpb
        simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range] at hpb
        apply hpr
        rw [Nat.prime_def_lt]
        refine ⟨hpb.1, fun d hd hdp => ?_⟩
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdp (by omega)
        rcases hpb.2 d hd with hlt | hne
        · omega
        · exact absurd (Nat.mod_eq_zero_of_dvd hdp) hne
    · intro p hp
      by_cases hcond : isPrimeB p = true ∧ n % p = 0
      · right
        have hpr : p.Prime := by
          simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            List.mem_range] at hcond
          rw [Nat.prime_def_lt]
          refine ⟨hcond.1.1, fun d hd hdp => ?_⟩
          have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdp (by omega)
          rcases hcond.1.2 d hd with hlt | hne
          · omega
          · exact absurd (Nat.mod_eq_zero_of_dvd hdp) hne
        have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hcond.2
        obtain ⟨k, _, hk1, hkmod, hkdvd, hkfac⟩ := sylow_constraints G hna p hpr hpdvd
        have hmeq : multAux p n n = n.factorization p := multAux_eq p hpr n n le_rfl hn0
        rw [hmeq]
        have hmpos : 0 < n / p ^ n.factorization p := by
          have hpow : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
          exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpow) (pow_pos hpr.pos _)
        have hkle : k ≤ n / p ^ n.factorization p := Nat.le_of_dvd hmpos hkdvd
        refine ⟨k, Nat.lt_succ_of_le hkle, ⟨⟨⟨hk1, hkmod⟩, Nat.mod_eq_zero_of_dvd hkdvd⟩, ?_⟩⟩
        rw [factMod_eq]
        exact Nat.mod_eq_zero_of_dvd hkfac
      · left
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : isPrimeB p = true
        · right; exact fun h2 => hcond ⟨h1, h2⟩
        · left; simpa using h1
  exact sylowOkB_only_56_60 n (List.mem_range.mpr (Nat.lt_succ_of_le h100)) hok

-- Helper: count non-identity elements in a pairwise-disjoint family of Sylow `p`-subgroups.
open Classical in
private lemma card_union_sylow_ne_one (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (p : ℕ) [Fact p.Prime] [Fintype (Sylow p G)] [DecidableEq (Sylow p G)]
    (hdisj : ∀ P Q : Sylow p G, P ≠ Q → (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥) :
    (Finset.univ.biUnion fun P : Sylow p G =>
      Finset.univ.filter fun g : G => g ∈ P ∧ g ≠ 1).card =
      Nat.card (Sylow p G) * (p ^ (Nat.card G).factorization p - 1) := by
  have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow p G)) : Set (Sylow p G))
      (fun P : Sylow p G => Finset.univ.filter fun g : G => g ∈ P ∧ g ≠ 1) := by
    intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hgP hgQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgP hgQ
    have hinf : g ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := ⟨hgP.1, hgQ.1⟩
    rw [hdisj P Q hPQ, Subgroup.mem_bot] at hinf
    exact hgP.2 hinf
  rw [Finset.card_biUnion hpw]
  have hterm : ∀ P : Sylow p G,
      (Finset.univ.filter fun g : G => g ∈ P ∧ g ≠ 1).card =
        p ^ (Nat.card G).factorization p - 1 := by
    intro P
    have hfilt : (Finset.univ.filter fun g : G => g ∈ P ∧ g ≠ 1) =
        (Finset.univ.filter fun g : G => g ∈ P).erase 1 := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
    have h1mem : (1 : G) ∈ Finset.univ.filter (fun g : G => g ∈ P) := by simp
    have hcardP : (Finset.univ.filter fun g : G => g ∈ P).card = p ^ (Nat.card G).factorization p := by
      rw [← P.card_eq_multiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
    rw [hfilt, Finset.card_erase_of_mem h1mem, hcardP]
  simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

/-- Helper: if `H ≤ K` are finite subgroups with equal cardinality, then `H = K`. -/
private lemma eq_of_le_of_natCard_eq {G : Type} [Group G] [Finite G] {H K : Subgroup G}
    (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  have hsub : (Finset.univ.filter fun g : G => g ∈ H) ⊆ Finset.univ.filter fun g : G => g ∈ K := by
    intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; exact hle hg
  have hceq : (Finset.univ.filter fun g : G => g ∈ H).card =
      (Finset.univ.filter fun g : G => g ∈ K).card := by
    simpa only [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] using hcard
  have hfeq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hceq.symm)
  ext g
  have hm : g ∈ Finset.univ.filter (fun g : G => g ∈ H) ↔
      g ∈ Finset.univ.filter (fun g : G => g ∈ K) := by rw [hfeq]
  simpa using hm

/-- Helper: two distinct Sylow `p`-subgroups of prime order `p` intersect trivially. -/
private lemma inf_eq_bot_of_sylow_card_prime {G : Type} [Group G] [Finite G]
    (p : ℕ) [hp : Fact p.Prime] (hfac : (Nat.card G).factorization p = 1)
    (P Q : Sylow p G) (hPQ : P ≠ Q) : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
  have hcardP : Nat.card (P : Subgroup G) = p := by
    rw [P.card_eq_multiplicity, hfac, pow_one]
  have hdvd : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∣ p := by
    have h1 := Subgroup.card_dvd_of_le (H := (P : Subgroup G) ⊓ (Q : Subgroup G)) (K := P) inf_le_left
    rwa [hcardP] at h1
  rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exact Subgroup.card_eq_one.mp h1
  · exfalso
    have heq : (P : Subgroup G) ⊓ (Q : Subgroup G) = P :=
      eq_of_le_of_natCard_eq inf_le_left (hp'.trans hcardP.symm)
    have hle : (P : Subgroup G) ≤ Q := by rw [← heq]; exact inf_le_right
    exact hPQ (Sylow.ext (P.is_maximal' Q.isPGroup' hle).symm)

/-- A simple group cannot have order 56. -/
private lemma not_card_56 (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ ∀ a b : G, a * b = b * a) (h56 : Nat.card G = 56) : False := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Fintype (Sylow 7 G) := Fintype.ofFinite (Sylow 7 G)
  haveI : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
  have hfac7 : (Nat.card G).factorization 7 = 1 := by
    rw [h56, ← multAux_eq 7 (by decide) 56 56 le_rfl (by decide)]; decide
  have hfac2 : (Nat.card G).factorization 2 = 3 := by
    rw [h56, ← multAux_eq 2 (by decide) 56 56 le_rfl (by decide)]; decide
  obtain ⟨k7, hk7_eq, hk7_gt, hk7_mod, hk7_dvd, _⟩ :=
    sylow_constraints G hna 7 (by decide) (by rw [h56]; decide)
  rw [hfac7, h56] at hk7_dvd
  have hk7_8 : k7 = 8 := by
    have hle : k7 ≤ 8 := Nat.le_of_dvd (by decide) hk7_dvd
    omega
  have hcardS7 : (Finset.univ.biUnion fun Q : Sylow 7 G =>
      Finset.univ.filter fun g : G => g ∈ Q ∧ g ≠ 1).card = 48 := by
    rw [card_union_sylow_ne_one G 7 (inf_eq_bot_of_sylow_card_prime 7 hfac7),
      ← hk7_eq, hk7_8, hfac7]; decide
  obtain ⟨k2, hk2_eq, hk2_gt, _, _, _⟩ :=
    sylow_constraints G hna 2 (by decide) (by rw [h56]; decide)
  have : Nontrivial (Sylow 2 G) := Finite.one_lt_card_iff_nontrivial.mp (hk2_eq ▸ hk2_gt)
  obtain ⟨P₁, P₂, hP12⟩ := exists_pair_ne (Sylow 2 G)
  have hcardP1 : Nat.card (P₁ : Subgroup G) = 8 := by rw [P₁.card_eq_multiplicity, hfac2]; decide
  have hcardP2 : Nat.card (P₂ : Subgroup G) = 8 := by rw [P₂.card_eq_multiplicity, hfac2]; decide
  have hex : ∃ x : G, x ∈ P₂ ∧ x ∉ P₁ := by
    by_contra hall
    push Not at hall
    have hle : (P₂ : Subgroup G) ≤ P₁ := hall
    exact hP12 (Sylow.ext (P₂.is_maximal' P₁.isPGroup' hle))
  obtain ⟨x, hx2, hx1⟩ := hex
  let S7 : Finset G := Finset.univ.biUnion fun Q : Sylow 7 G =>
    Finset.univ.filter fun g : G => g ∈ Q ∧ g ≠ 1
  let A : Finset G := Finset.univ.filter fun g : G => g ∈ (P₁ : Subgroup G)
  let B : Finset G := insert x A
  have hAcard : A.card = 8 := by
    simpa only [A, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] using hcardP1
  have hxA : x ∉ A := by simp [A]; exact hx1
  have hBcard : B.card = 9 := by rw [Finset.card_insert_of_notMem hxA, hAcard]
  have hdisj : Disjoint S7 B := by
    rw [Finset.disjoint_left]
    intro g hg7 hgB
    simp only [S7, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hg7
    obtain ⟨Q, hgQ, hgne1⟩ := hg7
    simp only [B, Finset.mem_insert, A, Finset.mem_filter, Finset.mem_univ, true_and] at hgB
    rcases hgB with rfl | hgP1
    · have hd := IsPGroup.disjoint_of_ne 2 7 (by decide) (P₂ : Subgroup G) (Q : Subgroup G)
        P₂.isPGroup' Q.isPGroup'
      exact hgne1 (Subgroup.disjoint_def.mp hd hx2 hgQ)
    · have hd := IsPGroup.disjoint_of_ne 2 7 (by decide) (P₁ : Subgroup G) (Q : Subgroup G)
        P₁.isPGroup' Q.isPGroup'
      exact hgne1 (Subgroup.disjoint_def.mp hd hgP1 hgQ)
  have hle : (S7 ∪ B).card ≤ Fintype.card G := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hcardS7, hBcard, ← Nat.card_eq_fintype_card, h56] at hle
  omega

/-- Every finite nonabelian simple group of order 60 has a subgroup of index 5. -/
private lemma exists_index_five_of_card_60 (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ ∀ a b : G, a * b = b * a) (h60 : Nat.card G = 60) :
    ∃ H : Subgroup G, H.index = 5 := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
  haveI : Fintype (Sylow 5 G) := Fintype.ofFinite (Sylow 5 G)
  have hfac2 : (Nat.card G).factorization 2 = 2 := by
    rw [h60, ← multAux_eq 2 (by decide) 60 60 le_rfl (by decide)]; decide
  have hfac5 : (Nat.card G).factorization 5 = 1 := by
    rw [h60, ← multAux_eq 5 (by decide) 60 60 le_rfl (by decide)]; decide
  obtain ⟨k2, hk2_eq, hk2_gt, hk2_mod, hk2_dvd, hk2_fac⟩ :=
    sylow_constraints G hna 2 (by decide) (by rw [h60]; decide)
  rw [hfac2, h60] at hk2_dvd
  rw [h60] at hk2_fac
  have hk2_cases : k2 = 5 ∨ k2 = 15 := by
    have h15 : 60 / 2 ^ 2 = 15 := by decide
    rw [h15] at hk2_dvd
    have hle : k2 ≤ 15 := Nat.le_of_dvd (by decide) hk2_dvd
    have hne3 : k2 ≠ 3 := by rintro rfl; exact absurd hk2_fac (by decide)
    interval_cases k2 <;> first
      | exact Or.inl rfl | exact Or.inr rfl | exact absurd hk2_dvd (by decide) | omega
  rcases hk2_cases with hk5 | hk15
  · let P : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
    refine ⟨Subgroup.normalizer (P : Set G), ?_⟩
    rw [← P.card_eq_index_normalizer, ← hk2_eq, hk5]
  · by_cases hpair : ∃ P Q : Sylow 2 G, P ≠ Q ∧ (P : Subgroup G) ⊓ (Q : Subgroup G) ≠ ⊥
    · obtain ⟨P, Q, hPQ, hDne⟩ := hpair
      let D : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G)
      have hcardP : Nat.card (P : Subgroup G) = 4 := by rw [P.card_eq_multiplicity, hfac2]; decide
      have hcardQ : Nat.card (Q : Subgroup G) = 4 := by rw [Q.card_eq_multiplicity, hfac2]; decide
      have hDdvd : Nat.card D ∣ 4 := by
        rw [← hcardP]; exact Subgroup.card_dvd_of_le inf_le_left
      have hDne1 : Nat.card D ≠ 1 := mt Subgroup.card_eq_one.mp hDne
      have hDne4 : Nat.card D ≠ 4 := fun h4 => by
        have heq : D = P := eq_of_le_of_natCard_eq inf_le_left (h4.trans hcardP.symm)
        have hle : (P : Subgroup G) ≤ Q := by rw [← heq]; exact inf_le_right
        exact hPQ (Sylow.ext (P.is_maximal' Q.isPGroup' hle).symm)
      have hcardD : Nat.card D = 2 := by
        have hle : Nat.card D ≤ 4 := Nat.le_of_dvd (by decide) hDdvd
        generalize Nat.card D = m at hDdvd hDne1 hDne4 hle ⊢
        interval_cases m <;> first | rfl | exact absurd hDdvd (by decide) | omega
      have hcommP := IsPGroup.isMulCommutative_of_card_eq_prime_sq (G := P) (p := 2) hcardP
      have hcommQ := IsPGroup.isMulCommutative_of_card_eq_prime_sq (G := Q) (p := 2) hcardQ
      let N : Subgroup G := Subgroup.normalizer (D : Set G)
      have hleN : ∀ (R : Subgroup G), D ≤ R → IsMulCommutative R → R ≤ N := by
        intro R hDR hcommR x hxR
        rw [Subgroup.mem_normalizer_iff]
        intro d
        constructor
        · intro hd
          have hc : x * d = d * x := congrArg Subtype.val (hcommR.is_comm.comm ⟨x, hxR⟩ ⟨d, hDR hd⟩)
          rw [hc, mul_inv_cancel_right]
          exact hd
        · intro hxd
          have hxinv : x⁻¹ ∈ R := R.inv_mem hxR
          have hc : x⁻¹ * (x * d * x⁻¹) = (x * d * x⁻¹) * x⁻¹ :=
            congrArg Subtype.val (hcommR.is_comm.comm ⟨x⁻¹, hxinv⟩ ⟨x * d * x⁻¹, hDR hxd⟩)
          have h1 : x⁻¹ * (x * d * x⁻¹) * x = d := by group
          have h2 : (x * d * x⁻¹) * x⁻¹ * x = x * d * x⁻¹ := by group
          rw [← h1, hc, h2]
          exact hxd
      have hPN : (P : Subgroup G) ≤ N := hleN P inf_le_left hcommP
      have hQN : (Q : Subgroup G) ≤ N := hleN Q inf_le_right hcommQ
      have h4dvdN : 4 ∣ Nat.card N := by rw [← hcardP]; exact Subgroup.card_dvd_of_le hPN
      have hNdvd60 : Nat.card N ∣ 60 := by rw [← h60]; exact N.card_subgroup_dvd_card
      have hNgt4 : 4 < Nat.card N := by
        by_contra hle
        have hN4 : Nat.card N = 4 := le_antisymm (not_lt.mp hle) (Nat.le_of_dvd Nat.card_pos h4dvdN)
        have h1 : (P : Subgroup G) = N := eq_of_le_of_natCard_eq hPN (hcardP.trans hN4.symm)
        have h2 : (Q : Subgroup G) = N := eq_of_le_of_natCard_eq hQN (hcardQ.trans hN4.symm)
        exact hPQ (Sylow.ext (h1.trans h2.symm))
      have hNcases : Nat.card N = 12 ∨ Nat.card N = 20 ∨ Nat.card N = 60 := by
        have hle : Nat.card N ≤ 60 := Nat.le_of_dvd (by decide) hNdvd60
        generalize Nat.card N = m at h4dvdN hNdvd60 hNgt4 hle ⊢
        interval_cases m <;> first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
          | exact absurd hNdvd60 (by decide) | exact absurd h4dvdN (by decide) | omega
      rcases hNcases with hN12 | hN20 | hN60
      · refine ⟨N, ?_⟩
        have hmul := N.card_mul_index
        rw [hN12, h60] at hmul
        omega
      · exfalso
        have hNidx : N.index = 3 := by
          have hmul := N.card_mul_index
          rw [hN20, h60] at hmul
          omega
        haveI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
        have hcardQ3 : Fintype.card (G ⧸ N) = 3 := by
          rw [← Nat.card_eq_fintype_card]; exact hNidx
        have : Nontrivial (G ⧸ N) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hact : ∃ (g : G) (x : G ⧸ N), g • x ≠ x := by
          obtain ⟨x, y, hxy⟩ := exists_pair_ne (G ⧸ N)
          obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
          exact ⟨g, x, by rw [hg]; exact hxy.symm⟩
        have hfac := two_mul_card_dvd_factorial_of_action G hna hact
        rw [h60, hcardQ3] at hfac
        exact absurd hfac (by decide)
      · exfalso
        have hNtop : N = ⊤ := by
          have hmul := N.card_mul_index
          rw [hN60, h60] at hmul
          exact Subgroup.index_eq_one.mp (by omega)
        have hDnorm : D.Normal := Subgroup.normalizer_eq_top_iff.mp hNtop
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hDnorm with hbot | htop
        · exact hDne hbot
        · rw [htop, Subgroup.card_top, h60] at hcardD
          omega
    · exfalso
      push Not at hpair
      let S2 : Finset G := Finset.univ.biUnion fun P : Sylow 2 G =>
        Finset.univ.filter fun g : G => g ∈ P ∧ g ≠ 1
      let S5 : Finset G := Finset.univ.biUnion fun Q : Sylow 5 G =>
        Finset.univ.filter fun g : G => g ∈ Q ∧ g ≠ 1
      have hS2 : S2.card = 45 := by
        rw [card_union_sylow_ne_one G 2 hpair, ← hk2_eq, hk15, hfac2]; decide
      obtain ⟨k5, hk5_eq, hk5_gt, hk5_mod, hk5_dvd, _⟩ :=
        sylow_constraints G hna 5 (by decide) (by rw [h60]; decide)
      rw [hfac5, h60] at hk5_dvd
      have hk5_6 : k5 = 6 := by
        have h12 : 60 / 5 ^ 1 = 12 := by decide
        rw [h12] at hk5_dvd
        have hle : k5 ≤ 12 := Nat.le_of_dvd (by decide) hk5_dvd
        have hne11 : k5 ≠ 11 := by rintro rfl; exact absurd hk5_dvd (by decide)
        omega
      have hS5 : S5.card = 24 := by
        rw [card_union_sylow_ne_one G 5 (inf_eq_bot_of_sylow_card_prime 5 hfac5),
          ← hk5_eq, hk5_6, hfac5]; decide
      have hdisj : Disjoint S2 S5 := by
        rw [Finset.disjoint_left]
        intro g hg2 hg5
        simp only [S2, S5, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hg2 hg5
        obtain ⟨P, hgP, hgne1⟩ := hg2
        obtain ⟨Q, hgQ, _⟩ := hg5
        have hd := IsPGroup.disjoint_of_ne 2 5 (by decide) (P : Subgroup G) (Q : Subgroup G)
          P.isPGroup' Q.isPGroup'
        exact hgne1 (Subgroup.disjoint_def.mp hd hgP hgQ)
      have hle : (S2 ∪ S5).card ≤ Fintype.card G := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, hS2, hS5, ← Nat.card_eq_fintype_card, h60] at hle
      omega

/-- Every finite nonabelian simple group of order 60 is isomorphic to `A_5`. -/
private lemma card_60_iso_A5 (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ ∀ a b : G, a * b = b * a) (h60 : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  obtain ⟨H, hH5⟩ := exists_index_five_of_card_60 G hna h60
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hcard5 : Fintype.card (G ⧸ H) = 5 := by
    rw [← Nat.card_eq_fintype_card]; exact hH5
  have : Nontrivial (G ⧸ H) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hact : ∃ (g : G) (x : G ⧸ H), g • x ≠ x := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (G ⧸ H)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    exact ⟨g, x, by rw [hg]; exact hxy.symm⟩
  obtain ⟨f, hf⟩ := simple_nonabelian_embeds_alt G hna hact
  have hcardAlt : Fintype.card (alternatingGroup (G ⧸ H)) = 60 := by
    rw [card_alternatingGroup, hcard5]; decide
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf, by rw [← Nat.card_eq_fintype_card, h60, hcardAlt]⟩
  let e1 : G ≃* alternatingGroup (G ⧸ H) := MulEquiv.ofBijective f hbij
  let e2 : alternatingGroup (G ⧸ H) ≃* alternatingGroup (Fin 5) :=
    Equiv.altCongrHom (Fintype.equivFinOfCardEq hcard5)
  exact ⟨e1.trans e2⟩

/-- Every finite nonabelian simple group of order `≤ 100` is isomorphic to `A_5`. -/
theorem simple_nonabelian_le_100_iso_A5 (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (h100 : Nat.card G ≤ 100) (hna : ¬ ∀ a b : G, a * b = b * a) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  rcases card_eq_56_or_60 G h100 hna with h56 | h60
  · exact False.elim (not_card_56 G hna h56)
  · exact card_60_iso_A5 G hna h60

end Mo501537Small

theorem OMA.solution : OMA.R_mo_501537_R1_H2_R1_H1_R1.H1 := by
  intro G H _ _ _ _ _ _ h100 hnaG hnaH hnoGH _ hcardEq
  obtain ⟨eG⟩ := Mo501537Small.simple_nonabelian_le_100_iso_A5 G h100 hnaG
  obtain ⟨eH⟩ := Mo501537Small.simple_nonabelian_le_100_iso_A5 H (hcardEq ▸ h100) hnaH
  exact False.elim (hnoGH ⟨(eG.trans eH.symm).toMonoidHom, (eG.trans eH.symm).injective⟩)
