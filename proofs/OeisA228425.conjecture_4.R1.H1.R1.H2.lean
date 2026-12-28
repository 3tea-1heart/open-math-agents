import OMAReductions.R_OeisA228425_conjecture_4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-!
# Sparsity of Solutions to the Pell-Type Equation in `OeisA228425.conjecture_4.R1.H1.R1.H2`

We prove `OMA.R_OeisA228425_conjecture_4_R1_H1_R1.H2`: for every `m > 5` with `m ≡ 0 [MOD 6]`,
for all sufficiently large `n`, any finite set `s` of positive integers `z` with
`z ^ 2 ≤ (m + 5) * n ^ 2` admitting `u : ℤ` such that
`u ^ 2 - 8 * (m + 1) * z ^ 2 = (6 * n + m - 5) ^ 2 - 4 * (m + 1) * (3 * n ^ 2 - n)`
has cardinality at most `Nat.nthRoot 3 ((m + 5) * n ^ 2)`.

Let `D = 8 * (m + 1)` and `K = 4 * (m + 1) * (3 * n ^ 2 - n) - (6 * n + m - 5) ^ 2`.
For large `n`, `0 < K ≤ 12 * (m + 1) * n ^ 2`. Taking `u ≥ 0`, each solution `(u, z)` with
`g = gcd(u.natAbs, z)` satisfies `g ^ 2 ∣ K` and gives a primitive solution `(u', z')` to
`u' ^ 2 - D * z' ^ 2 = -K'` (`K' = K / g ^ 2`), which determines a unique residue
`r ∈ ZMod K'` with `r ^ 2 = D` and `u' ≡ r * z' (mod K')`.
If two distinct solutions `0 < z1 < z2` map to the same `(g, r)`, then
`A = u2' * z1' - u1' * z2'` and `B = D * z1' * z2' - u1' * u2'` are divisible by `K'`,
with `A > 0` and `(B / K') ^ 2 - D * (A / K') ^ 2 = 1`, forcing `b = B / K' ≥ 2`.
From `z1' * B + u1' * A = K' * z2'` we get `z2 ≥ 2 * z1`.
Hence every fiber `(g, r)` contains at most `Nat.log 2 ((m + 5) * n) + 1` elements.
Counting square roots of `D` mod `K'` via prime powers and CRT gives `≤ (2 * D) ^ 2 * τ(K')`,
and summing over `g ∣ K` yields `s.card ≤ (Nat.log 2 B + 1) * (2 * D) ^ 2 * τ(K) ^ 2`.
Using the elementary bounds `τ(K) ^ 8 ≤ (2 ^ 64) ^ 256 * K` and `(Nat.log 2 B + 1) ^ 12 ≤ 2 ^ 120 * B`
yields `s.card ^ 12 ≤ C(m) * n ^ 7 ≤ ((m + 5) * n ^ 2) ^ 4`, hence `s.card ^ 3 ≤ (m + 5) * n ^ 2`
for all sufficiently large `n`.
-/

namespace OMA.P_OeisA228425_conjecture_4_R1_H1_R1_H2

open Finset Filter

section SquareRootsMod

/-- Finset of square roots of `D` in `ZMod M`. -/
private noncomputable def sqRoots (D M : ℕ) [NeZero M] : Finset (ZMod M) :=
  by
    classical
    exact Finset.univ.filter fun r : ZMod M => r ^ 2 = (D : ZMod M)

private lemma mem_sqRoots {D M : ℕ} [NeZero M] {r : ZMod M} :
    r ∈ sqRoots D M ↔ r ^ 2 = (D : ZMod M) := by
  classical
  simp [sqRoots]

private lemma sqRoots_congr {D a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    (sqRoots D a).card = (sqRoots D b).card := by
  subst h
  rfl

private lemma prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  dsimp only [Finsupp.prod] at h
  rwa [Nat.support_factorization] at h

private lemma sqRoots_mul_coprime (D a b : ℕ) (hcop : a.Coprime b)
    [NeZero a] [NeZero b] [NeZero (a * b)] :
    (sqRoots D (a * b)).card = (sqRoots D a).card * (sqRoots D b).card := by
  classical
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  have hcard : (sqRoots D (a * b)).card =
      ((sqRoots D a) ×ˢ (sqRoots D b)).card := by
    refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
    · intro r hr
      rw [mem_sqRoots] at hr
      rw [mem_product, mem_sqRoots, mem_sqRoots]
      have he : e (r ^ 2) = e (D : ZMod (a * b)) := congrArg e hr
      rw [map_pow, map_natCast] at he
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · intro r1 _ r2 _ h
      exact e.injective h
    · intro p hp
      rw [mem_product, mem_sqRoots, mem_sqRoots] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [mem_sqRoots]
      apply e.injective
      rw [map_pow, map_natCast, e.apply_symm_apply]
      ext
      · exact hp.1
      · exact hp.2
  rw [hcard, Finset.card_product]

private lemma sqRoots_prime_pow_le {D p e : ℕ} (hD : 0 < D) (hp : p.Prime) [NeZero (p ^ e)] :
    (sqRoots D (p ^ e)).card ≤ 2 * (p ^ (2 * D).factorization p) * (if p ∣ 2 * D then p else 1) := by
  classical
  by_cases hne : (sqRoots D (p ^ e)).Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    rw [mem_sqRoots] at hr0
    set k := (2 * D).factorization p
    set c := if p ∣ 2 * D then p else 1
    have h2D_ne : 2 * D ≠ 0 := by omega
    by_cases he0 : e = 0
    · subst he0
      have hcard1 : (sqRoots D (p ^ 0)).card ≤ 1 := by
        calc (sqRoots D (p ^ 0)).card ≤ (Finset.univ : Finset (ZMod (p ^ 0))).card :=
              Finset.card_le_univ _
          _ = p ^ 0 := ZMod.card (p ^ 0)
          _ = 1 := pow_zero p
      have hpos : 1 ≤ 2 * p ^ k * c := by
        have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
        have hc : 1 ≤ c := by dsimp [c]; split_ifs <;> [exact hp.pos; exact le_rfl]
        nlinarith
      exact hcard1.trans hpos
    · by_cases hsmall : p ^ e ≤ p ^ k * c
      · have hle : (sqRoots D (p ^ e)).card ≤ p ^ e := by
          calc (sqRoots D (p ^ e)).card ≤ (Finset.univ : Finset (ZMod (p ^ e))).card :=
                Finset.card_le_univ _
            _ = p ^ e := ZMod.card (p ^ e)
        nlinarith
      · have hm_eq : p ^ k * c = p ^ (if p ∣ 2 * D then k + 1 else 0) := by
          by_cases hdvd : p ∣ 2 * D
          · simp [c, hdvd, pow_succ]
          · have hk0 : k = 0 := Nat.factorization_eq_zero_of_not_dvd hdvd
            simp [c, hdvd, hk0]
        set m := if p ∣ 2 * D then k + 1 else 0
        have hm_lt : m < e := by
          by_contra hge
          push Not at hge
          apply hsmall
          rw [hm_eq]
          exact Nat.pow_le_pow_right hp.pos hge
        have hnotdvd : ¬ ((p ^ (k + 1) : ℕ) ∣ 2 * r0.val) := by
          intro hdiv
          have hr0_eq : ((r0.val : ℕ) : ZMod (p ^ e)) = r0 := ZMod.natCast_zmod_val r0
          have hzdvd : ((p ^ e : ℕ) : ℤ) ∣ ((r0.val : ℤ) ^ 2 - (D : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, hr0_eq, hr0, sub_self]
          have h2div : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (2 * (r0.val : ℤ)) := by exact_mod_cast hdiv
          have h4div : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (4 * (r0.val : ℤ) ^ 2) := by
            have : (4 * (r0.val : ℤ) ^ 2) = (2 * (r0.val : ℤ)) * (2 * (r0.val : ℤ)) := by ring
            rw [this]
            exact dvd_mul_of_dvd_left h2div _
          have hk1_le_e : k + 1 ≤ e := by
            by_cases hdvd : p ∣ 2 * D
            · dsimp [m] at hm_lt; rw [if_pos hdvd] at hm_lt; omega
            · have hk0 : k = 0 := Nat.factorization_eq_zero_of_not_dvd hdvd
              omega
          have hpe_div : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
            exact_mod_cast Nat.pow_dvd_pow p hk1_le_e
          have h4D_div : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (4 * (D : ℤ)) := by
            have h1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (4 * ((r0.val : ℤ) ^ 2 - (D : ℤ))) :=
              dvd_mul_of_dvd_right (dvd_trans hpe_div hzdvd) 4
            have h2 : (4 * (D : ℤ)) = 4 * (r0.val : ℤ) ^ 2 - 4 * ((r0.val : ℤ) ^ 2 - (D : ℤ)) := by
              ring
            rw [h2]
            exact dvd_sub h4div h1
          have h4D_nat : p ^ (k + 1) ∣ 4 * D := by exact_mod_cast h4D_div
          by_cases hp2 : p = 2
          · subst hp2
            have hk_pos : 1 ≤ k := by
              have : 2 ∣ 2 * D := dvd_mul_right 2 D
              exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two h2D_ne this
            have hr0_div : 2 ^ k ∣ r0.val := by
              rw [pow_succ'] at hdiv
              exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdiv
            have hr0sq_div : ((2 ^ k : ℕ) : ℤ) ∣ (r0.val : ℤ) ^ 2 := by
              have : 2 ^ k ∣ r0.val ^ 2 := dvd_trans hr0_div (dvd_pow_self _ (by decide))
              exact_mod_cast this
            have hpk_le : ((2 ^ k : ℕ) : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
              exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
            have hD_div : 2 ^ k ∣ D := by
              have hsub : ((2 ^ k : ℕ) : ℤ) ∣ (D : ℤ) := by
                have : (D : ℤ) = (r0.val : ℤ) ^ 2 - ((r0.val : ℤ) ^ 2 - (D : ℤ)) := by ring
                rw [this]
                exact dvd_sub hr0sq_div (dvd_trans hpk_le hzdvd)
              exact_mod_cast hsub
            have h2D_div : 2 ^ (k + 1) ∣ 2 * D := by
              rw [pow_succ']
              exact Nat.mul_dvd_mul_left 2 hD_div
            have hle_fac := (Nat.prime_two.pow_dvd_iff_le_factorization h2D_ne).mp h2D_div
            omega
          · have hcop : Nat.Coprime (p ^ (k + 1)) 2 :=
              ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left _
            have h4D' : p ^ (k + 1) ∣ 2 * (2 * D) := by
              rwa [show 2 * (2 * D) = 4 * D by ring]
            have h2D_div : p ^ (k + 1) ∣ 2 * D := hcop.dvd_of_dvd_mul_left h4D'
            have hle_fac := (hp.pow_dvd_iff_le_factorization h2D_ne).mp h2D_div
            omega
        have hstep : ∀ r ∈ sqRoots D (p ^ e),
            ((p ^ (e - k) : ℕ) : ℤ) ∣ ((r.val : ℤ) - (r0.val : ℤ)) ∨
            ((p ^ (e - k) : ℕ) : ℤ) ∣ ((r.val : ℤ) + (r0.val : ℤ)) := by
          intro r hr
          rw [mem_sqRoots] at hr
          have hprod : ((p ^ e : ℕ) : ℤ) ∣
              (((r.val : ℤ) - (r0.val : ℤ)) * ((r.val : ℤ) + (r0.val : ℤ))) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have : (((r.val : ℤ) - (r0.val : ℤ)) * ((r.val : ℤ) + (r0.val : ℤ))) =
                (r.val : ℤ) ^ 2 - (r0.val : ℤ) ^ 2 := by ring
            rw [this]
            simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast,
              ZMod.natCast_zmod_val, hr, hr0, sub_self]
          have hprod_nat : p ^ e ∣ ((r.val : ℤ) - (r0.val : ℤ)).natAbs *
              ((r.val : ℤ) + (r0.val : ℤ)).natAbs := by
            rw [← Int.natAbs_mul]
            exact Int.natCast_dvd.mp hprod
          set A := ((r.val : ℤ) - (r0.val : ℤ)).natAbs
          set B := ((r.val : ℤ) + (r0.val : ℤ)).natAbs
          by_cases hA0 : A = 0
          · left
            have : (r.val : ℤ) - (r0.val : ℤ) = 0 := Int.natAbs_eq_zero.mp hA0
            rw [this]; exact dvd_zero _
          · by_cases hB0 : B = 0
            · right
              have : (r.val : ℤ) + (r0.val : ℤ) = 0 := Int.natAbs_eq_zero.mp hB0
              rw [this]; exact dvd_zero _
            · have hle_sum : e ≤ A.factorization p + B.factorization p := by
                have hfac := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hA0 hB0)).mp hprod_nat
                simpa [Nat.factorization_mul hA0 hB0] using hfac
              by_cases hA_le : A.factorization p ≤ k
              · right
                have hB_ge : e - k ≤ B.factorization p := by omega
                have hB_div : p ^ (e - k) ∣ B :=
                  (hp.pow_dvd_iff_le_factorization hB0).mpr hB_ge
                exact Int.natCast_dvd.mpr hB_div
              · by_cases hB_le : B.factorization p ≤ k
                · left
                  have hA_ge : e - k ≤ A.factorization p := by omega
                  have hA_div : p ^ (e - k) ∣ A :=
                    (hp.pow_dvd_iff_le_factorization hA0).mpr hA_ge
                  exact Int.natCast_dvd.mpr hA_div
                · exfalso
                  have hA_div : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((r.val : ℤ) - (r0.val : ℤ)) :=
                    Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hA0).mpr (by omega))
                  have hB_div : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((r.val : ℤ) + (r0.val : ℤ)) :=
                    Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hB0).mpr (by omega))
                  have h2r0 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (2 * (r0.val : ℤ)) := by
                    have : (2 * (r0.val : ℤ)) =
                        ((r.val : ℤ) + (r0.val : ℤ)) - ((r.val : ℤ) - (r0.val : ℤ)) := by ring
                    rw [this]
                    exact dvd_sub hB_div hA_div
                  exact hnotdvd (by exact_mod_cast h2r0)
        have hk_le_e : k ≤ e := by
          by_cases hdvd : p ∣ 2 * D
          · dsimp [m] at hm_lt; rw [if_pos hdvd] at hm_lt; omega
          · have hk0 : k = 0 := Nat.factorization_eq_zero_of_not_dvd hdvd
            omega
        have hsub : sqRoots D (p ^ e) ⊆
            (Finset.range (p ^ k)).image (fun t => r0 + ((t * p ^ (e - k) : ℕ) : ZMod (p ^ e))) ∪
            (Finset.range (p ^ k)).image (fun t => -r0 + ((t * p ^ (e - k) : ℕ) : ZMod (p ^ e))) := by
          intro r hr
          have hmem_coset (a : ZMod (p ^ e))
              (hdiv : ((p ^ (e - k) : ℕ) : ℤ) ∣ ((r.val : ℤ) - (a.val : ℤ))) :
              r ∈ (Finset.range (p ^ k)).image (fun t => a + ((t * p ^ (e - k) : ℕ) : ZMod (p ^ e))) := by
            have hd_div : p ^ (e - k) ∣ (r - a).val := by
              have hz : ((p ^ (e - k) : ℕ) : ℤ) ∣ ((r - a).val : ℤ) := by
                have hdiff : ((p ^ e : ℕ) : ℤ) ∣ (((r - a).val : ℤ) - ((r.val : ℤ) - (a.val : ℤ))) := by
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
                have hpek : ((p ^ (e - k) : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
                  exact_mod_cast Nat.pow_dvd_pow p (Nat.sub_le e k)
                have hcomb := dvd_add (dvd_trans hpek hdiff) hdiv
                simpa using hcomb
              exact_mod_cast hz
            obtain ⟨t, ht⟩ := hd_div
            have ht_lt : t < p ^ k := by
              have hlt : (r - a).val < p ^ e := ZMod.val_lt (r - a)
              have hpe_eq : p ^ e = p ^ (e - k) * p ^ k := by
                rw [← pow_add, Nat.sub_add_cancel hk_le_e]
              rw [ht, hpe_eq] at hlt
              exact Nat.lt_of_mul_lt_mul_left hlt
            refine Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
            have hcast : ((t * p ^ (e - k) : ℕ) : ZMod (p ^ e)) = r - a := by
              rw [mul_comm, ← ht, ZMod.natCast_zmod_val]
            rw [hcast, add_sub_cancel]
          rcases hstep r hr with hminus | hplus
          · exact Finset.mem_union_left _ (hmem_coset r0 hminus)
          · refine Finset.mem_union_right _ (hmem_coset (-r0) ?_)
            have hneg_eq : ((p ^ e : ℕ) : ℤ) ∣ (((-r0).val : ℤ) + (r0.val : ℤ)) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, neg_add_cancel]
            have hpek : ((p ^ (e - k) : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
              exact_mod_cast Nat.pow_dvd_pow p (Nat.sub_le e k)
            have hcomb := dvd_sub hplus (dvd_trans hpek hneg_eq)
            have : ((r.val : ℤ) + (r0.val : ℤ)) - (((-r0).val : ℤ) + (r0.val : ℤ)) =
                (r.val : ℤ) - ((-r0).val : ℤ) := by ring
            rwa [this] at hcomb
        have hcard_le : (sqRoots D (p ^ e)).card ≤ 2 * p ^ k := by
          calc (sqRoots D (p ^ e)).card
              ≤ ((Finset.range (p ^ k)).image _ ∪ (Finset.range (p ^ k)).image _).card :=
                Finset.card_le_card hsub
            _ ≤ ((Finset.range (p ^ k)).image _).card + ((Finset.range (p ^ k)).image _).card :=
                Finset.card_union_le _ _
            _ ≤ (Finset.range (p ^ k)).card + (Finset.range (p ^ k)).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ = 2 * p ^ k := by simp [two_mul]
        have hc_ge : 1 ≤ c := by dsimp [c]; split_ifs <;> [exact hp.pos; exact le_rfl]
        nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Global bound on square roots of `D` modulo any `M > 0`:
`|(sqRoots D M)| ≤ (2 * D) ^ 2 * M.divisors.card`. -/
private lemma sqRoots_card_le {D M : ℕ} (hD : 0 < D) (hM : 0 < M) [NeZero M] :
    (sqRoots D M).card ≤ (2 * D) ^ 2 * M.divisors.card := by
  suffices h : ∀ (M : ℕ) [NeZero M], 0 < M →
      (sqRoots D M).card ≤
        (∏ p ∈ M.primeFactors,
          (p ^ (2 * D).factorization p) * (if p ∣ 2 * D then p else 1)) * M.divisors.card by
    have hM' := h M hM
    refine hM'.trans (Nat.mul_le_mul_right _ ?_)
    have hdiv_prod :
        (∏ p ∈ M.primeFactors, (p ^ (2 * D).factorization p) * (if p ∣ 2 * D then p else 1)) ∣
        (2 * D) * (2 * D) := by
      rw [Finset.prod_mul_distrib]
      refine mul_dvd_mul ?_ ?_
      · have h1 : (∏ p ∈ M.primeFactors, p ^ (2 * D).factorization p) ∣
            (∏ p ∈ (2 * D).primeFactors, p ^ (2 * D).factorization p) := by
          rw [← Finset.prod_filter_mul_prod_filter_not M.primeFactors (fun p => p ∈ (2 * D).primeFactors)]
          have hrest : ∏ p ∈ M.primeFactors.filter (fun p => p ∉ (2 * D).primeFactors),
              p ^ (2 * D).factorization p = 1 := by
            refine Finset.prod_eq_one fun p hp => ?_
            have hnot : p ∉ (2 * D).primeFactors := (Finset.mem_filter.mp hp).2
            have hf0 : (2 * D).factorization p = 0 := by
              by_contra hne
              exact hnot (Nat.support_factorization (2 * D) ▸ Finsupp.mem_support_iff.mpr hne)
            simp [hf0]
          rw [hrest, mul_one]
          exact Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp => (Finset.mem_filter.mp hp).2)
        rwa [prod_primeFactors_pow (by omega : 2 * D ≠ 0)] at h1
      · have hsub : M.primeFactors.filter (fun p => p ∣ 2 * D) ⊆ (2 * D).primeFactors := by
          intro p hp
          obtain ⟨hpM, hpdvd⟩ := Finset.mem_filter.mp hp
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpM, hpdvd, by omega⟩
        have hrew : (∏ p ∈ M.primeFactors, if p ∣ 2 * D then p else 1) =
            ∏ p ∈ M.primeFactors.filter (fun p => p ∣ 2 * D), p := by
          rw [Finset.prod_filter]
        rw [hrew]
        have hd1 : (∏ p ∈ M.primeFactors.filter (fun p => p ∣ 2 * D), p) ∣
            ∏ p ∈ (2 * D).primeFactors, p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        exact dvd_trans hd1 (Nat.prod_primeFactors_dvd (2 * D))
    rw [sq]
    exact Nat.le_of_dvd (by positivity) hdiv_prod
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro _ hM
    by_cases hM1 : M = 1
    · subst hM1
      have hcard1 : (sqRoots D 1).card ≤ 1 := by
        calc (sqRoots D 1).card ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_le_univ _
          _ = 1 := by simp
      simpa using hcard1
    · let p := M.minFac
      have hp : p.Prime := Nat.minFac_prime hM1
      let e := M.factorization p
      have he_pos : 0 < e :=
        Nat.Prime.factorization_pos_of_dvd hp hM.ne' (Nat.minFac_dvd M)
      let M' := M / p ^ e
      have hpe_dvd : p ^ e ∣ M := Nat.ordProj_dvd M p
      have hM_eq : p ^ e * M' = M := Nat.mul_div_cancel' hpe_dvd
      have hM'_pos : 0 < M' := by
        by_contra h0
        have hM'0 : M' = 0 := Nat.eq_zero_of_not_pos h0
        rw [hM'0, mul_zero] at hM_eq
        omega
      have hM'_lt : M' < M := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
        calc M' = 1 * M' := (one_mul M').symm
          _ < p ^ e * M' := Nat.mul_lt_mul_of_pos_right hpe_gt hM'_pos
          _ = M := hM_eq
      have hcop : (p ^ e).Coprime M' := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp hM.ne'
      have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
      have : NeZero M' := ⟨hM'_pos.ne'⟩
      have : NeZero (p ^ e * M') := ⟨(Nat.mul_pos (pow_pos hp.pos e) hM'_pos).ne'⟩
      have hsplit_roots : (sqRoots D M).card = (sqRoots D (p ^ e)).card * (sqRoots D M').card := by
        rw [← sqRoots_congr hM_eq]
        exact sqRoots_mul_coprime D (p ^ e) M' hcop
      have hpf_eq : M.primeFactors = insert p M'.primeFactors := by
        rw [← hM_eq, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hM'_pos.ne',
          Nat.primeFactors_pow p he_pos.ne', hp.primeFactors]
        ext q
        simp
      have hp_notMem : p ∉ M'.primeFactors := by
        intro hmem
        exact Nat.not_dvd_ordCompl hp hM.ne' (Nat.dvd_of_mem_primeFactors hmem)
      have hdiv_mul : M.divisors.card = (p ^ e).divisors.card * M'.divisors.card := by
        rw [Nat.card_divisors hM.ne', Nat.card_divisors hM'_pos.ne',
          Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range,
          hpf_eq, Finset.prod_insert hp_notMem]
        congr 1
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqp : q ≠ p := fun h => hp_notMem (h ▸ hq)
        rw [← hM_eq, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hM'_pos.ne',
          Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      have hpe_divs : 2 ≤ (p ^ e).divisors.card := by
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        omega
      have hprod_eq :
          (∏ q ∈ M.primeFactors, (q ^ (2 * D).factorization q) * (if q ∣ 2 * D then q else 1)) =
          ((p ^ (2 * D).factorization p) * (if p ∣ 2 * D then p else 1)) *
            ∏ q ∈ M'.primeFactors, (q ^ (2 * D).factorization q) * (if q ∣ 2 * D then q else 1) := by
        rw [hpf_eq, Finset.prod_insert hp_notMem]
      have h1 := sqRoots_prime_pow_le (D := D) (p := p) (e := e) hD hp
      have h2 := ih M' hM'_lt hM'_pos
      rw [hsplit_roots, hdiv_mul, hprod_eq]
      calc (sqRoots D (p ^ e)).card * (sqRoots D M').card
          ≤ (2 * p ^ (2 * D).factorization p * (if p ∣ 2 * D then p else 1)) *
            ((∏ q ∈ M'.primeFactors,
              (q ^ (2 * D).factorization q) * (if q ∣ 2 * D then q else 1)) * M'.divisors.card) :=
            Nat.mul_le_mul h1 h2
        _ ≤ ((p ^ e).divisors.card * (p ^ (2 * D).factorization p * (if p ∣ 2 * D then p else 1))) *
            ((∏ q ∈ M'.primeFactors,
              (q ^ (2 * D).factorization q) * (if q ∣ 2 * D then q else 1)) * M'.divisors.card) := by
            have hstep1 : 2 * p ^ (2 * D).factorization p * (if p ∣ 2 * D then p else 1) ≤
                (p ^ e).divisors.card *
                  (p ^ (2 * D).factorization p * (if p ∣ 2 * D then p else 1)) := by
              rw [mul_assoc]
              exact Nat.mul_le_mul_right _ hpe_divs
            exact Nat.mul_le_mul_right _ hstep1
        _ = ((p ^ (2 * D).factorization p * (if p ∣ 2 * D then p else 1)) *
              ∏ q ∈ M'.primeFactors,
                (q ^ (2 * D).factorization q) * (if q ∣ 2 * D then q else 1)) *
            ((p ^ e).divisors.card * M'.divisors.card) := by ring

end SquareRootsMod

section DivisorBound

/-- `(e + 1) ^ 8 ≤ p ^ e` for all `p ≥ 256` and `e : ℕ`. -/
private lemma succ_pow_eight_le_pow {p e : ℕ} (hp : 256 ≤ p) :
    (e + 1) ^ 8 ≤ p ^ e := by
  have h1 : e + 1 ≤ 2 ^ e := by
    induction e with
    | zero => decide
    | succ e ih =>
      have : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']
      omega
  calc (e + 1) ^ 8 ≤ (2 ^ e) ^ 8 := Nat.pow_le_pow_left h1 8
    _ = (2 ^ 8) ^ e := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 256 ^ e := by norm_num
    _ ≤ p ^ e := Nat.pow_le_pow_left hp e

/-- `(e + 1) ^ 8 ≤ 2 ^ 64 * p ^ e` for all `p ≥ 2` and `e : ℕ`. -/
private lemma succ_pow_eight_small_prime {p e : ℕ} (hp : 2 ≤ p) :
    (e + 1) ^ 8 ≤ 2 ^ 64 * p ^ e := by
  suffices h : (e + 1) ^ 8 ≤ 2 ^ 64 * 2 ^ e by
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e))
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases he : e < 64
    · have hbase : e + 2 ≤ 256 := by omega
      calc (e + 2) ^ 8 ≤ 256 ^ 8 := Nat.pow_le_pow_left hbase 8
        _ = 2 ^ 64 := by norm_num
        _ ≤ 2 ^ 64 * 2 ^ (e + 1) := Nat.le_mul_of_pos_right _ (by positivity)
    · have hstep : (e + 2) ^ 8 ≤ 2 * (e + 1) ^ 8 := by
        have hlin : 12 * (e + 2) ≤ 13 * (e + 1) := by omega
        have hpow : (12 * (e + 2)) ^ 8 ≤ (13 * (e + 1)) ^ 8 := Nat.pow_le_pow_left hlin 8
        rw [mul_pow, mul_pow] at hpow
        have hnum : 13 ^ 8 ≤ 2 * 12 ^ 8 := by decide
        have h2 : 12 ^ 8 * (e + 2) ^ 8 ≤ 12 ^ 8 * (2 * (e + 1) ^ 8) := by
          calc 12 ^ 8 * (e + 2) ^ 8 ≤ 13 ^ 8 * (e + 1) ^ 8 := hpow
            _ ≤ (2 * 12 ^ 8) * (e + 1) ^ 8 := Nat.mul_le_mul_right _ hnum
            _ = 12 ^ 8 * (2 * (e + 1) ^ 8) := by ring
        exact Nat.le_of_mul_le_mul_left h2 (by decide)
      calc (e + 2) ^ 8 ≤ 2 * (e + 1) ^ 8 := hstep
        _ ≤ 2 * (2 ^ 64 * 2 ^ e) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ 64 * 2 ^ (e + 1) := by rw [pow_succ']; ring

/-- Elementary divisor bound: there exists `C` such that `τ(K) ^ 8 ≤ C * K` for all `K > 0`. -/
private lemma exists_divisors_pow_eight_bound :
    ∃ C : ℕ, ∀ K : ℕ, 0 < K → K.divisors.card ^ 8 ≤ C * K := by
  refine ⟨(2 ^ 64) ^ 256, fun K hK => ?_⟩
  rw [Nat.card_divisors hK.ne', ← Finset.prod_pow]
  have hfactor : ∏ p ∈ K.primeFactors, (K.factorization p + 1) ^ 8 ≤
      ∏ p ∈ K.primeFactors, (if p < 256 then 2 ^ 64 else 1) * p ^ (K.factorization p) := by
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hlt : p < 256
    · rw [if_pos hlt]
      exact succ_pow_eight_small_prime hprime.two_le
    · rw [if_neg hlt, one_mul]
      exact succ_pow_eight_le_pow (by omega)
  refine hfactor.trans ?_
  rw [Finset.prod_mul_distrib, prod_primeFactors_pow hK.ne']
  refine Nat.mul_le_mul_right K ?_
  have hsub : K.primeFactors.filter (· < 256) ⊆ Finset.range 256 := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  calc (∏ p ∈ K.primeFactors, if p < 256 then 2 ^ 64 else 1)
      = ∏ p ∈ K.primeFactors.filter (· < 256), (2 ^ 64 : ℕ) := by rw [Finset.prod_filter]
    _ = (2 ^ 64) ^ (K.primeFactors.filter (· < 256)).card := Finset.prod_const _
    _ ≤ (2 ^ 64) ^ (Finset.range 256).card :=
        Nat.pow_le_pow_right (by positivity) (Finset.card_le_card hsub)
    _ = (2 ^ 64) ^ 256 := by simp

end DivisorBound

section PellGap

/-- Doubling gap for solutions in the same congruence class:
if `0 < z1 < z2`, `u1, u2 ≥ 0`, `u1^2 - D * z1^2 = -K`, `u2^2 - D * z2^2 = -K`,
and `K ∣ (u2 * z1 - u1 * z2)` and `K ∣ (D * z1 * z2 - u1 * u2)`, then `2 * z1 ≤ z2`. -/
private lemma doubling_gap {D K z1 z2 : ℕ} {u1 u2 : ℤ}
    (hD : 0 < D) (hK : 0 < K)
    (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (heq1 : u1 ^ 2 - (D : ℤ) * (z1 : ℤ) ^ 2 = -(K : ℤ))
    (heq2 : u2 ^ 2 - (D : ℤ) * (z2 : ℤ) ^ 2 = -(K : ℤ))
    (hdvdA : (K : ℤ) ∣ (u2 * (z1 : ℤ) - u1 * (z2 : ℤ)))
    (hdvdB : (K : ℤ) ∣ ((D : ℤ) * (z1 : ℤ) * (z2 : ℤ) - u1 * u2)) :
    2 * z1 ≤ z2 := by
  set A : ℤ := u2 * (z1 : ℤ) - u1 * (z2 : ℤ)
  set B : ℤ := (D : ℤ) * (z1 : ℤ) * (z2 : ℤ) - u1 * u2
  have hD' : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  have hK' : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  have hA_pos : 0 < A := by
    have hsq : (u1 * (z2 : ℤ)) ^ 2 < (u2 * (z1 : ℤ)) ^ 2 := by
      have h1 : (u2 * (z1 : ℤ)) ^ 2 - (u1 * (z2 : ℤ)) ^ 2 =
          (K : ℤ) * ((z2 : ℤ) ^ 2 - (z1 : ℤ) ^ 2) := by
        linear_combination (z1 : ℤ) ^ 2 * heq2 - (z2 : ℤ) ^ 2 * heq1
      have hdiff : (0 : ℤ) < (z2 : ℤ) ^ 2 - (z1 : ℤ) ^ 2 := by
        have : (z1 : ℤ) < (z2 : ℤ) := by exact_mod_cast hz12
        nlinarith
      nlinarith
    have h1 : 0 ≤ u1 * (z2 : ℤ) := by positivity
    have h2 : 0 ≤ u2 * (z1 : ℤ) := by positivity
    dsimp [A]
    nlinarith
  have hmul : B ^ 2 - (D : ℤ) * A ^ 2 = (K : ℤ) ^ 2 := by
    dsimp [A, B]
    linear_combination (u2 ^ 2 - (D : ℤ) * (z2 : ℤ) ^ 2) * heq1 - (K : ℤ) * heq2
  have hB_pos : 0 < B := by
    have hsq1 : u1 ^ 2 < (D : ℤ) * (z1 : ℤ) ^ 2 := by linarith
    have hsq2 : u2 ^ 2 < (D : ℤ) * (z2 : ℤ) ^ 2 := by linarith
    have hprod : (u1 * u2) ^ 2 < ((D : ℤ) * (z1 : ℤ) * (z2 : ℤ)) ^ 2 := by
      have hL : (u1 * u2) ^ 2 = u1 ^ 2 * u2 ^ 2 := by ring
      have hR : ((D : ℤ) * (z1 : ℤ) * (z2 : ℤ)) ^ 2 =
          ((D : ℤ) * (z1 : ℤ) ^ 2) * ((D : ℤ) * (z2 : ℤ) ^ 2) := by ring
      rw [hL, hR]
      nlinarith [sq_nonneg u1, sq_nonneg u2]
    have h1 : 0 ≤ u1 * u2 := by positivity
    have h2 : 0 ≤ (D : ℤ) * (z1 : ℤ) * (z2 : ℤ) := by positivity
    dsimp [B]
    nlinarith
  obtain ⟨a, ha⟩ := hdvdA
  obtain ⟨b, hb⟩ := hdvdB
  have ha_ge : 1 ≤ a := by nlinarith
  have hb_sq : b ^ 2 - (D : ℤ) * a ^ 2 = 1 := by
    rw [ha, hb] at hmul
    have hKsq : (K : ℤ) ^ 2 ≠ 0 := by positivity
    have hfac : (K : ℤ) ^ 2 * (b ^ 2 - (D : ℤ) * a ^ 2 - 1) = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd h0 hKsq
    · linarith
  have hb_pos : 0 < b := by nlinarith
  have hb_ge2 : 2 ≤ b := by
    by_contra hlt
    have hb1 : b = 1 := by omega
    rw [hb1] at hb_sq
    nlinarith
  have hrec : (K : ℤ) * (z2 : ℤ) = (z1 : ℤ) * B + u1 * A := by
    dsimp [A, B]
    linear_combination (z2 : ℤ) * heq1
  rw [ha, hb] at hrec
  have hz2_eq : (z2 : ℤ) = b * (z1 : ℤ) + a * u1 := by
    have hfac : (K : ℤ) * ((z2 : ℤ) - (b * (z1 : ℤ) + a * u1)) = 0 := by
      linear_combination hrec
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd h0 hK'.ne'
    · linarith
  have hz1' : (0 : ℤ) < (z1 : ℤ) := by exact_mod_cast hz1
  have hge : 2 * (z1 : ℤ) ≤ (z2 : ℤ) := by nlinarith
  exact_mod_cast hge

/-- Any finite set of positive naturals `≤ B` in which any two distinct elements satisfy
`2 * a ≤ b` has cardinality at most `Nat.log 2 B + 1`. -/
private lemma card_le_log_add_one_of_doubling {B : ℕ} {t : Finset ℕ}
    (hpos : ∀ z ∈ t, 0 < z)
    (hle : ∀ z ∈ t, z ≤ B)
    (hgap : ∀ a ∈ t, ∀ b ∈ t, a < b → 2 * a ≤ b) :
    t.card ≤ Nat.log 2 B + 1 := by
  have hinj : Set.InjOn (fun z => Nat.log 2 z) (t : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · have h2 : 2 * a ≤ b := hgap a ha b hb hab
      have hlog : Nat.log 2 a + 1 ≤ Nat.log 2 b := by
        have h1 : Nat.log 2 (2 * a) = Nat.log 2 a + 1 := by
          rw [mul_comm]
          exact Nat.log_mul_base (by decide : 1 < 2) (hpos a ha).ne'
        rw [← h1]
        exact Nat.log_mono_right h2
      omega
    · have h2 : 2 * b ≤ a := hgap b hb a ha hba
      have hlog : Nat.log 2 b + 1 ≤ Nat.log 2 a := by
        have h1 : Nat.log 2 (2 * b) = Nat.log 2 b + 1 := by
          rw [mul_comm]
          exact Nat.log_mul_base (by decide : 1 < 2) (hpos b hb).ne'
        rw [← h1]
        exact Nat.log_mono_right h2
      omega
  have hsub : t.image (fun z => Nat.log 2 z) ⊆ Finset.range (Nat.log 2 B + 1) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hle z hz)))
  calc t.card = (t.image (fun z => Nat.log 2 z)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (Nat.log 2 B + 1)).card := Finset.card_le_card hsub
    _ = Nat.log 2 B + 1 := Finset.card_range _

/-- Key counting lemma: for `D > 0`, `K > 0`, any finite set `s` of `0 < z ≤ B`
admitting `u : ℤ` with `u ^ 2 - D * z ^ 2 = -K` satisfies
`s.card ≤ (Nat.log 2 B + 1) * (2 * D) ^ 2 * K.divisors.card ^ 2`. -/
private lemma pell_solutions_card_le {D K B : ℕ} (hD : 0 < D) (hK : 0 < K)
    {s : Finset ℕ}
    (hs : ∀ z ∈ s, 0 < z ∧ z ≤ B ∧ ∃ u : ℤ, u ^ 2 - (D : ℤ) * (z : ℤ) ^ 2 = -(K : ℤ)) :
    s.card ≤ (Nat.log 2 B + 1) * (2 * D) ^ 2 * K.divisors.card ^ 2 := by
  classical
  let u : ℕ → ℕ := fun z =>
    if hz : z ∈ s then (hs z hz).2.2.choose.natAbs else 0
  have hu : ∀ z ∈ s, (u z : ℤ) ^ 2 - (D : ℤ) * (z : ℤ) ^ 2 = -(K : ℤ) := by
    intro z hz
    simp only [u, hz, ↓reduceDIte, Int.natAbs_sq]
    exact (hs z hz).2.2.choose_spec
  let g : ℕ → ℕ := fun z => Nat.gcd (u z) z
  have hg_mem : ∀ z ∈ s, g z ∈ K.divisors := by
    intro z hz
    have heq := hu z hz
    have hgu : g z ∣ u z := Nat.gcd_dvd_left _ _
    have hgz : g z ∣ z := Nat.gcd_dvd_right _ _
    have hg2 : ((g z) ^ 2 : ℤ) ∣ -(K : ℤ) := by
      rw [← heq]
      have h1 : ((g z) ^ 2 : ℤ) ∣ ((u z : ℤ) ^ 2) := by exact_mod_cast pow_dvd_pow_of_dvd hgu 2
      have h2 : ((g z) ^ 2 : ℤ) ∣ ((D : ℤ) * (z : ℤ) ^ 2) :=
        dvd_mul_of_dvd_right (by exact_mod_cast pow_dvd_pow_of_dvd hgz 2) _
      exact dvd_sub h1 h2
    have hg2K : (g z) ^ 2 ∣ K := by
      have : ((g z) ^ 2 : ℤ) ∣ (K : ℤ) := dvd_neg.mp hg2
      exact_mod_cast this
    have hgK : g z ∣ K := dvd_trans (dvd_pow_self _ (by decide)) hg2K
    exact Nat.mem_divisors.mpr ⟨hgK, hK.ne'⟩
  have hfib_sum : s.card = ∑ d ∈ K.divisors, (s.filter fun z => g z = d).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hz => ⟨g z, hg_mem z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
    · intro d1 _ d2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact hne ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2)
  rw [hfib_sum]
  have hfib_le : ∀ d ∈ K.divisors,
      (s.filter fun z => g z = d).card ≤ (Nat.log 2 B + 1) * (2 * D) ^ 2 * K.divisors.card := by
    intro d hd
    set sd := s.filter fun z => g z = d
    by_cases hne : sd.Nonempty
    · obtain ⟨z0, hz0⟩ := hne
      obtain ⟨hz0s, hgz0⟩ := Finset.mem_filter.mp hz0
      have hd_pos : 0 < d := by
        rw [← hgz0]
        exact Nat.gcd_pos_of_pos_right _ (hs z0 hz0s).1
      have hd2K : d ^ 2 ∣ K := by
        have hgu : d ∣ u z0 := hgz0 ▸ Nat.gcd_dvd_left _ _
        have hgz : d ∣ z0 := hgz0 ▸ Nat.gcd_dvd_right _ _
        have heq := hu z0 hz0s
        have hg2 : ((d ^ 2 : ℕ) : ℤ) ∣ -(K : ℤ) := by
          rw [← heq]
          exact dvd_sub (by exact_mod_cast pow_dvd_pow_of_dvd hgu 2)
            (dvd_mul_of_dvd_right (by exact_mod_cast pow_dvd_pow_of_dvd hgz 2) _)
        exact_mod_cast dvd_neg.mp hg2
      let K' := K / d ^ 2
      have hK'_eq : d ^ 2 * K' = K := Nat.mul_div_cancel' hd2K
      have hK'_pos : 0 < K' := by
        by_contra h0
        have hK'0 : K' = 0 := Nat.eq_zero_of_not_pos h0
        rw [hK'0, mul_zero] at hK'_eq
        omega
      have : NeZero K' := ⟨hK'_pos.ne'⟩
      have hprim : ∀ z ∈ sd,
          ((u z / d : ℕ) : ℤ) ^ 2 - (D : ℤ) * ((z / d : ℕ) : ℤ) ^ 2 = -(K' : ℤ) ∧
          Nat.Coprime (z / d) K' := by
        intro z hz
        obtain ⟨hzs, hgz⟩ := Finset.mem_filter.mp hz
        have hdu : d ∣ u z := hgz ▸ Nat.gcd_dvd_left _ _
        have hdz : d ∣ z := hgz ▸ Nat.gcd_dvd_right _ _
        have hu_eq : d * (u z / d) = u z := Nat.mul_div_cancel' hdu
        have hz_eq : d * (z / d) = z := Nat.mul_div_cancel' hdz
        have heq := hu z hzs
        have heq' : ((u z / d : ℕ) : ℤ) ^ 2 - (D : ℤ) * ((z / d : ℕ) : ℤ) ^ 2 = -(K' : ℤ) := by
          have h1 : (d : ℤ) ^ 2 * (((u z / d : ℕ) : ℤ) ^ 2 - (D : ℤ) * ((z / d : ℕ) : ℤ) ^ 2 + (K' : ℤ)) = 0 := by
            have hKcast : (d : ℤ) ^ 2 * (K' : ℤ) = (K : ℤ) := by exact_mod_cast hK'_eq
            have hucast : (d : ℤ) * ((u z / d : ℕ) : ℤ) = (u z : ℤ) := by exact_mod_cast hu_eq
            have hzcast : (d : ℤ) * ((z / d : ℕ) : ℤ) = (z : ℤ) := by exact_mod_cast hz_eq
            calc (d : ℤ) ^ 2 * (((u z / d : ℕ) : ℤ) ^ 2 - (D : ℤ) * ((z / d : ℕ) : ℤ) ^ 2 + (K' : ℤ))
                = ((d : ℤ) * ((u z / d : ℕ) : ℤ)) ^ 2 - (D : ℤ) * ((d : ℤ) * ((z / d : ℕ) : ℤ)) ^ 2 +
                    (d : ℤ) ^ 2 * (K' : ℤ) := by ring
              _ = (u z : ℤ) ^ 2 - (D : ℤ) * (z : ℤ) ^ 2 + (K : ℤ) := by rw [hucast, hzcast, hKcast]
              _ = 0 := by linarith
          have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := by positivity
          rcases mul_eq_zero.mp h1 with h0 | h0
          · exact absurd h0 hd2_ne
          · linarith
        have hcop_uz : Nat.Coprime (u z / d) (z / d) := by
          have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right (u z) (hs z hzs).1)
          simpa [g, hgz] using this
        have hcop_zK : Nat.Coprime (z / d) K' := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne1
          set q := Nat.gcd (z / d) K'
          have hq_gt : 1 < q := by
            have hq_pos : 0 < q := Nat.gcd_pos_of_pos_right _ hK'_pos
            omega
          let p := q.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          have hpz : p ∣ z / d := dvd_trans (Nat.minFac_dvd q) (Nat.gcd_dvd_left _ _)
          have hpK : p ∣ K' := dvd_trans (Nat.minFac_dvd q) (Nat.gcd_dvd_right _ _)
          have hpu2 : (p : ℤ) ∣ ((u z / d : ℕ) : ℤ) ^ 2 := by
            have : ((u z / d : ℕ) : ℤ) ^ 2 = (D : ℤ) * ((z / d : ℕ) : ℤ) ^ 2 - (K' : ℤ) := by
              linarith
            rw [this]
            exact dvd_sub (dvd_mul_of_dvd_right (dvd_trans (by exact_mod_cast hpz) (dvd_pow_self _ (by decide))) _)
              (by exact_mod_cast hpK)
          have hpu2_nat : p ∣ (u z / d) ^ 2 := by exact_mod_cast hpu2
          have hpu : p ∣ u z / d := hp.dvd_of_dvd_pow hpu2_nat
          have hpgcd : p ∣ Nat.gcd (u z / d) (z / d) := Nat.dvd_gcd hpu hpz
          rw [hcop_uz] at hpgcd
          exact hp.not_dvd_one hpgcd
        exact ⟨heq', hcop_zK⟩
      let φ : ℕ → ZMod K' := fun z => ((u z / d : ℕ) : ZMod K') * ((z / d : ℕ) : ZMod K')⁻¹
      have hφ_mem : ∀ z ∈ sd, φ z ∈ sqRoots D K' := by
        intro z hz
        obtain ⟨heq', hcop⟩ := hprim z hz
        have hunit : IsUnit ((z / d : ℕ) : ZMod K') := (ZMod.isUnit_iff_coprime _ _).mpr hcop
        have hinv : ((z / d : ℕ) : ZMod K') * ((z / d : ℕ) : ZMod K')⁻¹ = 1 :=
          ZMod.mul_inv_of_unit _ hunit
        have hmod : ((u z / d : ℕ) : ZMod K') ^ 2 = (D : ZMod K') * ((z / d : ℕ) : ZMod K') ^ 2 := by
          have hzero : ((((u z / d : ℕ) : ℤ) ^ 2 - (D : ℤ) * ((z / d : ℕ) : ℤ) ^ 2 : ℤ) : ZMod K') = 0 := by
            rw [heq']
            simp
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hzero
          exact sub_eq_zero.mp hzero
        rw [mem_sqRoots]
        dsimp only [φ]
        rw [mul_pow, hmod, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
      have hsd_sum : sd.card = ∑ r ∈ sqRoots D K', (sd.filter fun z => φ z = r).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext z
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hz => ⟨φ z, hφ_mem z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
        · intro r1 _ r2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          exact hne ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2)
      have hsd_fib : ∀ r ∈ sqRoots D K', (sd.filter fun z => φ z = r).card ≤ Nat.log 2 B + 1 := by
        intro r hr
        refine card_le_log_add_one_of_doubling ?_ ?_ ?_
        · intro z hz
          exact (hs z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
        · intro z hz
          exact (hs z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).2.1
        · intro z1 hz1 z2 hz2 hlt
          obtain ⟨hz1d, hφ1⟩ := Finset.mem_filter.mp hz1
          obtain ⟨hz2d, hφ2⟩ := Finset.mem_filter.mp hz2
          obtain ⟨hz1s, hg1⟩ := Finset.mem_filter.mp hz1d
          obtain ⟨hz2s, hg2⟩ := Finset.mem_filter.mp hz2d
          obtain ⟨heq1', hcop1⟩ := hprim z1 hz1d
          obtain ⟨heq2', hcop2⟩ := hprim z2 hz2d
          have hdz1 : d ∣ z1 := hg1 ▸ Nat.gcd_dvd_right _ _
          have hdz2 : d ∣ z2 := hg2 ▸ Nat.gcd_dvd_right _ _
          have hz1_eq : d * (z1 / d) = z1 := Nat.mul_div_cancel' hdz1
          have hz2_eq : d * (z2 / d) = z2 := Nat.mul_div_cancel' hdz2
          have hz1'_pos : 0 < z1 / d := by
            have hz1pos := (hs z1 hz1s).1
            by_contra h0
            have hz0' : z1 / d = 0 := Nat.eq_zero_of_not_pos h0
            rw [hz0', mul_zero] at hz1_eq
            omega
          have hz12' : z1 / d < z2 / d := by
            by_contra hge
            have : z2 ≤ z1 := by
              rw [← hz1_eq, ← hz2_eq]
              exact Nat.mul_le_mul_left d (by omega)
            omega
          have hu1_mod : ((u z1 / d : ℕ) : ZMod K') = r * ((z1 / d : ℕ) : ZMod K') := by
            have hunit := (ZMod.isUnit_iff_coprime _ _).mpr hcop1
            have hinv : ((z1 / d : ℕ) : ZMod K')⁻¹ * ((z1 / d : ℕ) : ZMod K') = 1 := by
              rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hunit
            rw [← hφ1]
            dsimp only [φ]
            rw [mul_assoc, hinv, mul_one]
          have hu2_mod : ((u z2 / d : ℕ) : ZMod K') = r * ((z2 / d : ℕ) : ZMod K') := by
            have hunit := (ZMod.isUnit_iff_coprime _ _).mpr hcop2
            have hinv : ((z2 / d : ℕ) : ZMod K')⁻¹ * ((z2 / d : ℕ) : ZMod K') = 1 := by
              rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hunit
            rw [← hφ2]
            dsimp only [φ]
            rw [mul_assoc, hinv, mul_one]
          have hdvdA : (K' : ℤ) ∣ (((u z2 / d : ℕ) : ℤ) * ((z1 / d : ℕ) : ℤ) -
              ((u z1 / d : ℕ) : ℤ) * ((z2 / d : ℕ) : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
            rw [hu1_mod, hu2_mod]
            ring
          have hr2 : r ^ 2 = (D : ZMod K') := mem_sqRoots.mp hr
          have hdvdB : (K' : ℤ) ∣ ((D : ℤ) * ((z1 / d : ℕ) : ℤ) * ((z2 / d : ℕ) : ℤ) -
              ((u z1 / d : ℕ) : ℤ) * ((u z2 / d : ℕ) : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
            rw [hu1_mod, hu2_mod, ← hr2]
            ring
          have hgap' : 2 * (z1 / d) ≤ z2 / d :=
            doubling_gap hD hK'_pos hz1'_pos hz12' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              heq1' heq2' hdvdA hdvdB
          calc 2 * z1 = 2 * (d * (z1 / d)) := by rw [hz1_eq]
            _ = d * (2 * (z1 / d)) := by ring
            _ ≤ d * (z2 / d) := Nat.mul_le_mul_left d hgap'
            _ = z2 := hz2_eq
      have hK'_div : K'.divisors.card ≤ K.divisors.card := by
        have hK'dvdK : K' ∣ K := ⟨d ^ 2, by rw [mul_comm, hK'_eq]⟩
        exact Finset.card_le_card (Nat.divisors_subset_of_dvd hK.ne' hK'dvdK)
      calc sd.card = ∑ r ∈ sqRoots D K', (sd.filter fun z => φ z = r).card := hsd_sum
        _ ≤ ∑ _r ∈ sqRoots D K', (Nat.log 2 B + 1) := Finset.sum_le_sum hsd_fib
        _ = (sqRoots D K').card * (Nat.log 2 B + 1) := by simp
        _ ≤ ((2 * D) ^ 2 * K'.divisors.card) * (Nat.log 2 B + 1) :=
            Nat.mul_le_mul_right _ (sqRoots_card_le hD hK'_pos)
        _ ≤ ((2 * D) ^ 2 * K.divisors.card) * (Nat.log 2 B + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK'_div)
        _ = (Nat.log 2 B + 1) * (2 * D) ^ 2 * K.divisors.card := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc ∑ d ∈ K.divisors, (s.filter fun z => g z = d).card
      ≤ ∑ _d ∈ K.divisors, ((Nat.log 2 B + 1) * (2 * D) ^ 2 * K.divisors.card) :=
        Finset.sum_le_sum hfib_le
    _ = K.divisors.card * ((Nat.log 2 B + 1) * (2 * D) ^ 2 * K.divisors.card) := by simp
    _ = (Nat.log 2 B + 1) * (2 * D) ^ 2 * K.divisors.card ^ 2 := by ring

end PellGap

section Asymptotics

private lemma succ_pow_twelve_le (k : ℕ) : (k + 1) ^ 12 ≤ 2 ^ 120 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 128
    · have hbase : k + 2 ≤ 1024 := by omega
      calc (k + 2) ^ 12 ≤ 1024 ^ 12 := Nat.pow_le_pow_left hbase 12
        _ = 2 ^ 120 := by norm_num
        _ ≤ 2 ^ 120 * 2 ^ (k + 1) := Nat.le_mul_of_pos_right _ (by positivity)
    · have hstep : (k + 2) ^ 12 ≤ 2 * (k + 1) ^ 12 := by
        have hlin : 17 * (k + 2) ≤ 18 * (k + 1) := by omega
        have hpow : (17 * (k + 2)) ^ 12 ≤ (18 * (k + 1)) ^ 12 := Nat.pow_le_pow_left hlin 12
        rw [mul_pow, mul_pow] at hpow
        have hnum : 18 ^ 12 ≤ 2 * 17 ^ 12 := by decide
        have h2 : 17 ^ 12 * (k + 2) ^ 12 ≤ 17 ^ 12 * (2 * (k + 1) ^ 12) := by
          calc 17 ^ 12 * (k + 2) ^ 12 ≤ 18 ^ 12 * (k + 1) ^ 12 := hpow
            _ ≤ (2 * 17 ^ 12) * (k + 1) ^ 12 := Nat.mul_le_mul_right _ hnum
            _ = 17 ^ 12 * (2 * (k + 1) ^ 12) := by ring
        exact Nat.le_of_mul_le_mul_left h2 (by decide)
      calc (k + 2) ^ 12 ≤ 2 * (k + 1) ^ 12 := hstep
        _ ≤ 2 * (2 ^ 120 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ 120 * 2 ^ (k + 1) := by rw [pow_succ']; ring

/-- Elementary `log 2` polynomial upper bound: there exists `C` with `(Nat.log 2 B + 1) ^ 12 ≤ C * B`
for all `B ≥ 1`. -/
private lemma exists_log2_pow_twelve_bound :
    ∃ C : ℕ, ∀ B : ℕ, 1 ≤ B → (Nat.log 2 B + 1) ^ 12 ≤ C * B := by
  refine ⟨2 ^ 120, fun B hB => ?_⟩
  have h2k : 2 ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 (by omega)
  exact (succ_pow_twelve_le (Nat.log 2 B)).trans (Nat.mul_le_mul_left _ h2k)

private lemma pow12_eq (a b c : ℕ) :
    (a * b ^ 2 * c ^ 2) ^ 12 = a ^ 12 * b ^ 24 * (c ^ 8) ^ 3 := by ring

private lemma step2_eq (a b c d n : ℕ) :
    (a * (b * n)) * c * (d * (n ^ 2) ^ 3) = (a * b * c * d) * n ^ 7 := by ring

end Asymptotics

theorem main : OMA.R_OeisA228425_conjecture_4_R1_H1_R1.H2 := by
  intro m hm _hmod
  obtain ⟨Cdiv, hCdiv⟩ := exists_divisors_pow_eight_bound
  obtain ⟨Clog, hClog⟩ := exists_log2_pow_twelve_bound
  let D : ℕ := 8 * (m + 1)
  have hD : 0 < D := by dsimp [D]; omega
  let Cm : ℕ := Clog * (m + 5) * (2 * D) ^ 24 * (Cdiv * (12 * (m + 1))) ^ 3
  let N0 : ℕ := max (Cm + 1) (10 * m ^ 2 + 100)
  filter_upwards [eventually_ge_atTop N0] with n hn
  have hn_Cm : Cm < n := by omega
  have hn_big : 10 * m ^ 2 + 100 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  let rhs : ℤ := (6 * (n : ℤ) + (m : ℤ) - 5) ^ 2 - 4 * ((m : ℤ) + 1) * (3 * (n : ℤ) ^ 2 - (n : ℤ))
  have hrhs_neg : rhs < 0 := by
    have hm' : (6 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hn' : (10 * (m : ℤ) ^ 2 + 100) ≤ (n : ℤ) := by exact_mod_cast hn_big
    have hexpand : -rhs = 12 * ((m : ℤ) - 2) * (n : ℤ) ^ 2 -
        (16 * (m : ℤ) - 56) * (n : ℤ) - ((m : ℤ) - 5) ^ 2 := by
      dsimp [rhs]; ring
    have hterm1 : 12 * ((m : ℤ) - 2) * (n : ℤ) ^ 2 ≥ 48 * (n : ℤ) ^ 2 := by nlinarith
    have hterm2 : (16 * (m : ℤ) - 56) * (n : ℤ) ≤ 16 * (m : ℤ) * (n : ℤ) := by nlinarith
    have hterm3 : ((m : ℤ) - 5) ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
    nlinarith
  let K : ℕ := (-rhs).toNat
  have hK_eq : (K : ℤ) = -rhs := Int.toNat_of_nonneg (by omega)
  have hK_pos : 0 < K := by omega
  have hK_le : K ≤ 12 * (m + 1) * n ^ 2 := by
    have h1 : (K : ℤ) ≤ 12 * ((m : ℤ) + 1) * (n : ℤ) ^ 2 := by
      rw [hK_eq]
      dsimp [rhs]
      have hm' : (6 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have hn' : (10 * (m : ℤ) ^ 2 + 100) ≤ (n : ℤ) := by exact_mod_cast hn_big
      nlinarith [sq_nonneg (6 * (n : ℤ) + (m : ℤ) - 5)]
    exact_mod_cast h1
  let B : ℕ := (m + 5) * n
  have hB_pos : 1 ≤ B := by dsimp [B]; nlinarith
  intro s hs
  have hs' : ∀ z ∈ s, 0 < z ∧ z ≤ B ∧ ∃ u : ℤ, u ^ 2 - (D : ℤ) * (z : ℤ) ^ 2 = -(K : ℤ) := by
    intro z hz
    obtain ⟨hzpos, hzsq, u, hu⟩ := hs z hz
    refine ⟨hzpos, ?_, u, ?_⟩
    · have hBsq : z ^ 2 ≤ B ^ 2 := by
        calc z ^ 2 ≤ (m + 5) * n ^ 2 := hzsq
          _ ≤ (m + 5) ^ 2 * n ^ 2 := by nlinarith
          _ = B ^ 2 := by dsimp [B]; ring
      nlinarith
    · rw [hK_eq, neg_neg]
      dsimp only [D]
      push_cast
      exact hu
  have hcard := pell_solutions_card_le hD hK_pos hs'
  have hlog := hClog B hB_pos
  have hdiv := hCdiv K hK_pos
  have h12 : s.card ^ 12 ≤ ((m + 5) * n ^ 2) ^ 4 := by
    have hpow12 : s.card ^ 12 ≤
        (Nat.log 2 B + 1) ^ 12 * (2 * D) ^ 24 * (K.divisors.card ^ 8) ^ 3 := by
      calc s.card ^ 12 ≤ ((Nat.log 2 B + 1) * (2 * D) ^ 2 * K.divisors.card ^ 2) ^ 12 :=
            Nat.pow_le_pow_left hcard 12
        _ = (Nat.log 2 B + 1) ^ 12 * (2 * D) ^ 24 * (K.divisors.card ^ 8) ^ 3 :=
            pow12_eq (Nat.log 2 B + 1) (2 * D) K.divisors.card
    have hstep1 : (Nat.log 2 B + 1) ^ 12 * (2 * D) ^ 24 * (K.divisors.card ^ 8) ^ 3 ≤
        (Clog * B) * (2 * D) ^ 24 * (Cdiv * K) ^ 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hlog) (Nat.pow_le_pow_left hdiv 3)
    have hstep2 : (Clog * B) * (2 * D) ^ 24 * (Cdiv * K) ^ 3 ≤ Cm * n ^ 7 := by
      have hK3 : (Cdiv * K) ^ 3 ≤ (Cdiv * (12 * (m + 1))) ^ 3 * (n ^ 2) ^ 3 := by
        calc (Cdiv * K) ^ 3
            ≤ (Cdiv * (12 * (m + 1) * n ^ 2)) ^ 3 :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hK_le) 3
          _ = (Cdiv * (12 * (m + 1))) ^ 3 * (n ^ 2) ^ 3 := by rw [← mul_assoc, mul_pow]
      calc (Clog * B) * (2 * D) ^ 24 * (Cdiv * K) ^ 3
          ≤ (Clog * ((m + 5) * n)) * (2 * D) ^ 24 *
              ((Cdiv * (12 * (m + 1))) ^ 3 * (n ^ 2) ^ 3) :=
            Nat.mul_le_mul_left _ hK3
        _ = Cm * n ^ 7 := step2_eq Clog (m + 5) ((2 * D) ^ 24) ((Cdiv * (12 * (m + 1))) ^ 3) n
    have hstep3 : Cm * n ^ 7 ≤ ((m + 5) * n ^ 2) ^ 4 := by
      calc Cm * n ^ 7 ≤ n * n ^ 7 := Nat.mul_le_mul_right _ hn_Cm.le
        _ = n ^ 8 := by ring
        _ ≤ (m + 5) ^ 4 * n ^ 8 := Nat.le_mul_of_pos_left _ (by positivity)
        _ = ((m + 5) * n ^ 2) ^ 4 := by ring
    exact (hpow12.trans hstep1).trans (hstep2.trans hstep3)
  have hcube : s.card ^ 3 ≤ (m + 5) * n ^ 2 := by
    by_contra hgt
    push Not at hgt
    have hgt4 : ((m + 5) * n ^ 2) ^ 4 < (s.card ^ 3) ^ 4 :=
      Nat.pow_lt_pow_left hgt (by decide)
    have heq : (s.card ^ 3) ^ 4 = s.card ^ 12 := by ring
    omega
  exact (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hcube

end OMA.P_OeisA228425_conjecture_4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_OeisA228425_conjecture_4_R1_H1_R1.H2 :=
  OMA.P_OeisA228425_conjecture_4_R1_H1_R1_H2.main
