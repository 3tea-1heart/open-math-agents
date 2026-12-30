import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

-- Step OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @AndreaCicca
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/254588 (via GitHub, @PatrikCarvalho)

/-!
Eliminates squarefree fixed points of OeisA245211.a with 265, 299, 305, 335, or 355
distinct prime factors. Each 2^r + 1 factors into exactly six distinct primes, certified
by a recursive Pratt/Lucas certificate chain. By pigeonhole on 7 disjoint blocks of 17
positions, some cyclic window has 18 consecutive nonzero unit-walk residues modulo
3, 5, 11, 13, 19, forcing the starting residue to be -1 mod M. A 6-bit unused-token mask
and residue mod M then stay inside kernel-verified balanced BST tables whose image at
mask 0 excludes -1 mod M.
-/

namespace Counts265to355

open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)

section FiniteProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem closed_subset_is_all (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (f : ι → ι) (hf : ∀ i, p i ∣ 2 * p (f i) + 1)
    (S : Finset ι) (hS : S.Nonempty) (hclosed : ∀ i ∈ S, f i ∈ S) :
    S = univ := by
  have hdiv : (∏ i ∈ S, p i) ∣ ∏ i ∈ S, (2 * p i + 1) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hij
      apply Nat.coprime_iff_isRelPrime.mp
      exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hi h))
    · intro i him
      exact (hf i).trans (dvd_prod_of_mem _ (hclosed i him))
  obtain ⟨k, hk⟩ := hdiv
  have hSpos : 0 < ∏ i ∈ S, p i := prod_pos fun i _ => (hp i).pos
  have hkmin : 2 ^ S.card + 1 ≤ k := by
    have hstrict := baseProduct_lt p S hS hp
    rw [hk, mul_comm (∏ i ∈ S, p i) k] at hstrict
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hSpos).mp hstrict)
  let T : Finset ι := univ \ S
  have hdisj : Disjoint T S := disjoint_sdiff_self_left
  have hcover : T ∪ S = univ := sdiff_union_of_subset (subset_univ S)
  have hcard : Fintype.card ι = T.card + S.card := by
    rw [← card_union_of_disjoint hdisj, hcover, card_univ]
  have hremaining : k * (∏ i ∈ T, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i ∈ T, p i := by
    have htotal := hbalance
    rw [← hcover, prod_union hdisj, prod_union hdisj, hk] at htotal
    apply Nat.eq_of_mul_eq_mul_right hSpos
    nlinarith only [htotal]
  by_contra hproper
  have hT : T.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hempty
    apply hproper
    simpa only [hempty, empty_union] using hcover
  have hTpos : 0 < ∏ i ∈ T, p i := prod_pos fun i _ => (hp i).pos
  have hTbound : 2 ^ T.card * (∏ i ∈ T, p i) ≤
      ∏ i ∈ T, (2 * p i + 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun _ _ => Nat.le_succ _
  have hineq := Nat.mul_le_mul hkmin hTbound
  rw [hremaining, hcard, pow_add, ← mul_assoc] at hineq
  have hcancel : (2 ^ S.card + 1) * 2 ^ T.card ≤
      2 ^ T.card * 2 ^ S.card + 1 := le_of_mul_le_mul_right hineq hTpos
  have htwo : 2 ≤ 2 ^ T.card := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (card_pos.mpr hT)
  rw [add_mul, one_mul, mul_comm (2 ^ S.card)] at hcancel
  omega

private theorem enumerate_cycle [Nonempty ι] (f : ι → ι)
    (hfull : ∀ S : Finset ι, S.Nonempty →
      (∀ i ∈ S, f i ∈ S) → S = univ) :
    Bijective f ∧ ∃ e : Fin (Fintype.card ι) ≃ ι,
      ∀ i, e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) = f (e i) := by
  have hsurj : Surjective f := by
    have himage : univ.image f = univ := by
      apply hfull _ (univ_nonempty.image f)
      intro i _
      exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    intro y
    have hy : y ∈ univ.image f := by rw [himage]; exact mem_univ y
    obtain ⟨x, _, hxy⟩ := mem_image.mp hy
    exact ⟨x, hxy⟩
  have hinj : Injective f := Finite.injective_iff_surjective.mpr hsurj
  classical
  let x : ι := Classical.choice inferInstance
  let period : ℕ := minimalPeriod f x
  have hperiodpos : 0 < period :=
    minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
  let orbit : Finset ι := (range period).image (fun j => f^[j] x)
  have horbit : orbit = univ := by
    apply hfull
    · exact ⟨x, mem_image.mpr ⟨0, mem_range.mpr hperiodpos, rfl⟩⟩
    · intro y hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨(j + 1) % period,
        mem_range.mpr (Nat.mod_lt _ hperiodpos), ?_⟩
      dsimp only [period]
      rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have horbitcard : orbit.card = period := by
    dsimp only [orbit]
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hi) (mem_range.mp hj)).mp hij
  have hperiod : minimalPeriod f x = Fintype.card ι := by
    rw [horbit, card_univ] at horbitcard
    exact horbitcard.symm
  let enumerate : Fin (Fintype.card ι) → ι := fun i => f^[i.val] x
  have heinj : Injective enumerate := by
    intro i j hij
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [hperiod]; exact i.isLt)
      (by rw [hperiod]; exact j.isLt)).mp hij
  have hesurj : Surjective enumerate := by
    intro y
    have hy : y ∈ orbit := by rw [horbit]; exact mem_univ y
    obtain ⟨j, hj, hjy⟩ := mem_image.mp hy
    refine ⟨⟨j, ?_⟩, hjy⟩
    have hjlt : j < minimalPeriod f x := mem_range.mp hj
    rwa [hperiod] at hjlt
  refine ⟨⟨hinj, hsurj⟩, Equiv.ofBijective enumerate ⟨heinj, hesurj⟩, ?_⟩
  intro i
  change f^[((i.val + 1) % Fintype.card ι)] x = f (f^[i.val] x)
  have hindex : (i.val + 1) % Fintype.card ι =
      (i.val + 1) % minimalPeriod f x :=
    congrArg (fun k : ℕ => (i.val + 1) % k) hperiod.symm
  rw [hindex, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

private theorem prime_product_cycle [Nonempty ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hsize : 2 ≤ Fintype.card ι)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i) :
    ∃ P d : Fin (Fintype.card ι) → ℕ,
      (∀ i, (P i).Prime ∧ 2 ^ (Fintype.card ι - 1) < P i) ∧
      (∀ i, 2 * P ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * P i) ∧
      (∏ i, d i) = 2 ^ Fintype.card ι + 1 := by
  classical
  have hfactor (i : ι) : ∃ j, p i ∣ 2 * p j + 1 := by
    have hdiv : p i ∣ ∏ j, (2 * p j + 1) := by
      rw [hbalance]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem p (mem_univ i)) _
    obtain ⟨j, _, hj⟩ := ((hp i).prime.dvd_finsetProd_iff
      (fun j => 2 * p j + 1)).mp hdiv
    exact ⟨j, hj⟩
  choose f hf using hfactor
  obtain ⟨hbij, e, he⟩ := enumerate_cycle f
    (closed_subset_is_all p hp hi hbalance f hf)
  choose coefficient hc using hf
  have hcoeff : (∏ i, coefficient i) = 2 ^ Fintype.card ι + 1 := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, coefficient i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (hc i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ Fintype.card ι + 1) := by rw [hbalance]; ring
  refine ⟨fun i => p (e i), fun i => coefficient (e i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨hp _, large_prime p hp hsize hbalance _⟩
  · intro i
    change 2 * p (e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))) + 1 = coefficient (e i) * p (e i)
    rw [he i, hc (e i), mul_comm]
  · calc
      (∏ i, coefficient (e i)) = ∏ i, coefficient i :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = 2 ^ Fintype.card ι + 1 := hcoeff

end FiniteProducts

private theorem squarefree_cycle {n r : ℕ} (hs : Squarefree n)
    (ha : OeisA245211.a n = n) (hr : n.primeFactors.card = r) (hr3 : 3 ≤ r) :
    ∃ p d : Fin r → ℕ,
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * p i) ∧
      (∏ i, d i) = 2 ^ r + 1 := by
  classical
  let S := n.primeFactors
  have hcard : Fintype.card S = r := by simpa [S] using hr
  have hnonempty : S.Nonempty := card_pos.mp (by dsimp [S]; omega)
  let inst : Nonempty S := hnonempty.to_subtype
  have hbalance : (∏ i : S, (2 * (i : ℕ) + 1)) =
      (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
    calc
      (∏ i : S, (2 * (i : ℕ) + 1)) = ∏ p ∈ S, (2 * p + 1) :=
        prod_coe_sort S (fun p => 2 * p + 1)
      _ = (2 ^ S.card + 1) * ∏ p ∈ S, p := squarefree_fixed_point_product hs ha
      _ = (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
        rw [Fintype.card_coe]
        exact congrArg (fun v : ℕ => (2 ^ S.card + 1) * v)
          (prod_coe_sort S (fun p => p)).symm
  have hcycle := prime_product_cycle (fun i : S => (i : ℕ))
    (fun i => Nat.prime_of_mem_primeFactors i.property) Subtype.val_injective
    (by omega) hbalance
  cases hcard
  exact hcycle

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.eraseDups.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  have hqdup : q ∈ c.factors.eraseDups := by rwa [List.mem_eraseDups]
  exact fun heq => horder q hqdup ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime ++ verified, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simpa using hv
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    have hnext : ∀ r ∈ c.prime :: verified, Nat.Prime r := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr
    intro p hmem
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hmem
    rcases hmem with rfl | hmem | hmem
    · exact hp
    · exact ih (c.prime :: verified) hnext hs p (List.mem_append_left _ hmem)
    · exact hv p hmem

private def certs0 : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨331841, 6, [2, 2, 2, 2, 2, 2, 5, 17, 61]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨1321, 13, [2, 2, 2, 3, 5, 11]⟩,
  ⟨768614336404564651, 3, [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨18773, 2, [2, 2, 13, 19, 19]⟩,
  ⟨2441, 6, [2, 2, 2, 5, 61]⟩,
  ⟨63467, 2, [2, 13, 2441]⟩,
  ⟨4932274439, 7, [2, 7, 7, 13, 61, 63467]⟩,
  ⟨31347559232075126851, 3, [2, 3, 5, 5, 37, 61, 18773, 4932274439]⟩,
  ⟨1667, 2, [2, 7, 7, 17]⟩,
  ⟨5281057, 7, [2, 2, 2, 2, 2, 3, 3, 11, 1667]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨607, 3, [2, 3, 101]⟩,
  ⟨20639, 11, [2, 17, 607]⟩,
  ⟨30009107, 2, [2, 727, 20639]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨613, 2, [2, 2, 3, 3, 17]⟩,
  ⟨3497779, 2, [2, 3, 3, 317, 613]⟩,
  ⟨2238578561, 6, [2, 2, 2, 2, 2, 2, 2, 5, 3497779]⟩,
  ⟨67157356831, 13, [2, 3, 5, 2238578561]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨1319, 13, [2, 659]⟩,
  ⟨92251, 2, [2, 3, 3, 5, 5, 5, 41]⟩,
  ⟨36900401, 3, [2, 2, 2, 2, 5, 5, 92251]⟩,
  ⟨73800803, 2, [2, 36900401]⟩,
  ⟨442804819, 3, [2, 3, 73800803]⟩,
  ⟨32707335150617, 3, [2, 2, 2, 7, 1319, 442804819]⟩
]
private def verified0 : List ℕ := certs0.map Certificate.prime ++ []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certs0_ok : checkAll certs0 [] = true := by decide +kernel
private theorem verified0_prime : ∀ p ∈ verified0, Nat.Prime p :=
  checkAll_sound certs0 [] (by simp) certs0_ok

private def certs1 : List Certificate := [
  ⟨339763797544609397, 2, [2, 2, 7, 7, 53, 32707335150617]⟩,
  ⟨247054336699552168887961800292921715571154497761, 3, [2, 2, 2, 2, 2, 5, 7, 61, 5281057, 30009107, 67157356831, 339763797544609397]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨67254877, 2, [2, 2, 3, 3, 13, 131, 1097]⟩,
  ⟨28059810762433, 5, [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨2557, 2, [2, 2, 3, 3, 71]⟩,
  ⟨3457, 7, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨1583, 5, [2, 7, 113]⟩,
  ⟨151969, 7, [2, 2, 2, 2, 2, 3, 1583]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨2621, 2, [2, 2, 5, 131]⟩,
  ⟨5635151, 7, [2, 5, 5, 43, 2621]⟩,
  ⟨593783678966863030035641, 3, [2, 2, 2, 5, 37, 53, 2557, 3457, 151969, 5635151]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨7329169, 19, [2, 2, 2, 2, 3, 3, 7, 11, 661]⟩,
  ⟨131925043, 2, [2, 3, 3, 7329169]⟩,
  ⟨25561, 11, [2, 2, 2, 3, 3, 5, 71]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨4933, 2, [2, 2, 3, 3, 137]⟩,
  ⟨29599, 13, [2, 3, 4933]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨635917, 5, [2, 2, 3, 197, 269]⟩,
  ⟨2898666121583, 5, [2, 7, 11, 29599, 635917]⟩,
  ⟨102978012635357659, 2, [2, 3, 31, 191, 2898666121583]⟩,
  ⟨62816587707568171991, 13, [2, 5, 61, 102978012635357659]⟩,
  ⟨211946433387895805842577533, 5, [2, 2, 3, 11, 25561, 62816587707568171991]⟩,
  ⟨7206178735188457398647636123, 2, [2, 17, 211946433387895805842577533]⟩,
  ⟨14412357470376914797295272247, 5, [2, 7206178735188457398647636123]⟩,
  ⟨1007715965875748226745472989687556259131, 10, [2, 5, 53, 131925043, 14412357470376914797295272247]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨93131, 6, [2, 5, 67, 139]⟩,
  ⟨7327657, 19, [2, 2, 2, 3, 3, 7, 7, 31, 67]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨991, 6, [2, 3, 3, 5, 11]⟩,
  ⟨1058389, 2, [2, 2, 3, 89, 991]⟩,
  ⟨2385608807, 5, [2, 7, 7, 23, 1058389]⟩,
  ⟨6713103182899, 19, [2, 3, 7, 67, 2385608807]⟩,
  ⟨29, 2, [2, 2, 7]⟩
]
private def verified1 : List ℕ := certs1.map Certificate.prime ++ verified0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certs1_ok : checkAll certs1 verified0 = true := by decide +kernel
private theorem verified1_prime : ∀ p ∈ verified1, Nat.Prime p :=
  checkAll_sound certs1 verified0 verified0_prime certs1_ok

private def certs2 : List Certificate := [
  ⟨853, 2, [2, 2, 3, 71]⟩,
  ⟨10273, 10, [2, 2, 2, 2, 2, 3, 107]⟩,
  ⟨2969, 3, [2, 2, 2, 7, 53]⟩,
  ⟨961957, 2, [2, 2, 3, 3, 3, 3, 2969]⟩,
  ⟨1466733552386143, 6, [2, 3, 29, 853, 10273, 961957]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨3511, 7, [2, 3, 3, 3, 5, 13]⟩,
  ⟨7029023, 5, [2, 7, 11, 13, 3511]⟩,
  ⟨98406323, 5, [2, 7, 7029023]⟩,
  ⟨56659, 2, [2, 3, 7, 19, 71]⟩,
  ⟨1524481218751, 6, [2, 3, 5, 5, 5, 5, 5, 5, 7, 41, 56659]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨857, 3, [2, 2, 2, 107]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨6101, 2, [2, 2, 5, 5, 61]⟩,
  ⟨365327881, 17, [2, 2, 2, 3, 5, 499, 6101]⟩,
  ⟨1621, 2, [2, 2, 3, 3, 3, 3, 5]⟩,
  ⟨463, 3, [2, 3, 7, 11]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨1493, 2, [2, 2, 373]⟩,
  ⟨1382519, 13, [2, 463, 1493]⟩,
  ⟨33180457, 5, [2, 2, 2, 3, 1382519]⟩,
  ⟨132721829, 2, [2, 2, 33180457]⟩,
  ⟨11617672579687, 5, [2, 3, 3, 3, 1621, 132721829]⟩,
  ⟨1161767257968701, 2, [2, 2, 5, 5, 11617672579687]⟩,
  ⟨3410361140346170193272439733793, 3, [2, 2, 2, 2, 2, 293, 857, 365327881, 1161767257968701]⟩,
  ⟨117778458435251795375960085654195025977584016903194382913, 5, [2, 2, 2, 2, 2, 2, 3, 11, 109, 98406323, 1524481218751, 3410361140346170193272439733793]⟩,
  ⟨462968972850605487726216422914611666280373111850525667327093865346827818121, 3, [2, 2, 2, 5, 67, 1466733552386143, 117778458435251795375960085654195025977584016903194382913]⟩,
  ⟨2393, 3, [2, 2, 2, 13, 23]⟩,
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨2796203, 5, [2, 23, 89, 683]⟩,
  ⟨4447, 3, [2, 3, 3, 13, 19]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨1187, 2, [2, 593]⟩,
  ⟨16619, 2, [2, 7, 1187]⟩,
  ⟨104599987, 2, [2, 3, 1049, 16619]⟩,
  ⟨834490119087067, 5, [2, 3, 13, 23, 4447, 104599987]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨2273, 3, [2, 2, 2, 2, 2, 71]⟩,
  ⟨10093, 2, [2, 2, 3, 29, 29]⟩,
  ⟨17321, 3, [2, 2, 2, 5, 433]⟩
]
private def verified2 : List ℕ := certs2.map Certificate.prime ++ verified1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certs2_ok : checkAll certs2 verified1 = true := by decide +kernel
private theorem verified2_prime : ∀ p ∈ verified2, Nat.Prime p :=
  checkAll_sound certs2 verified1 verified1_prime certs2_ok

private def certs3 : List Certificate := [
  ⟨6091, 7, [2, 3, 5, 7, 29]⟩,
  ⟨9635963, 2, [2, 7, 113, 6091]⟩,
  ⟨208903749939098359960627, 2, [2, 3, 3, 7, 433, 2273, 10093, 17321, 9635963]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨719, 11, [2, 359]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨2459, 2, [2, 1229]⟩,
  ⟨1297, 10, [2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨5189, 2, [2, 2, 1297]⟩,
  ⟨6481953509, 2, [2, 2, 127, 2459, 5189]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨1399, 13, [2, 3, 233]⟩,
  ⟨4282183, 3, [2, 3, 3, 19, 19, 659]⟩,
  ⟨1893084589373, 2, [2, 2, 79, 1399, 4282183]⟩,
  ⟨40862051368744071061323811, 3, [2, 3, 3, 5, 37, 6481953509, 1893084589373]⟩,
  ⟨2227695087565244669346594167944817, 3, [2, 2, 2, 2, 7, 677, 719, 40862051368744071061323811]⟩,
  ⟨22263485343435683412693923533443917032613157943146077977190561, 15, [2, 2, 2, 2, 2, 5, 13, 23, 208903749939098359960627, 2227695087565244669346594167944817]⟩,
  ⟨14713, 5, [2, 2, 2, 3, 613]⟩,
  ⟨56409643, 3, [2, 3, 3, 3, 71, 14713]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨38381927, 5, [2, 11, 11, 199, 797]⟩,
  ⟨307055417, 3, [2, 2, 2, 38381927]⟩,
  ⟨13952598148481, 3, [2, 2, 2, 2, 2, 2, 2, 5, 71, 307055417]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨240899053, 2, [2, 2, 3, 199, 281, 359]⟩,
  ⟨15524635883992211, 6, [2, 5, 71, 139, 653, 240899053]⟩,
  ⟨919, 7, [2, 3, 3, 3, 17]⟩,
  ⟨3677, 2, [2, 2, 919]⟩,
  ⟨22063, 5, [2, 3, 3677]⟩,
  ⟨133633, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨1987, 2, [2, 3, 331]⟩,
  ⟨7949, 2, [2, 2, 1987]⟩,
  ⟨25621, 10, [2, 2, 3, 5, 7, 61]⟩,
  ⟨10183066451, 2, [2, 5, 5, 7949, 25621]⟩,
  ⟨997940512199, 7, [2, 7, 7, 10183066451]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨2417, 3, [2, 2, 2, 2, 151]⟩,
  ⟨3061, 6, [2, 2, 3, 3, 5, 17]⟩
]
private def verified3 : List ℕ := certs3.map Certificate.prime ++ verified2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certs3_ok : checkAll certs3 verified2 = true := by decide +kernel
private theorem verified3_prime : ∀ p ∈ verified3, Nat.Prime p :=
  checkAll_sound certs3 verified2 verified2_prime certs3_ok

private def certs4 : List Certificate := [
  ⟨3821, 3, [2, 2, 5, 191]⟩,
  ⟨7643, 2, [2, 3821]⟩,
  ⟨15287, 5, [2, 7643]⟩,
  ⟨458611, 3, [2, 3, 5, 15287]⟩,
  ⟨22460932337, 3, [2, 2, 2, 2, 3061, 458611]⟩,
  ⟨449218646741, 3, [2, 2, 5, 22460932337]⟩,
  ⟨14038895796406851211, 2, [2, 3, 5, 431, 2417, 449218646741]⟩,
  ⟨6709, 2, [2, 2, 3, 13, 43]⟩,
  ⟨1585605061, 2, [2, 2, 3, 3, 5, 13, 101, 6709]⟩,
  ⟨4376269968361, 17, [2, 2, 2, 3, 5, 23, 1585605061]⟩,
  ⟨494759770188148741931, 6, [2, 5, 19, 67, 83, 107, 4376269968361]⟩,
  ⟨222268187453619875640733914738520122510113, 3, [2, 2, 2, 2, 2, 14038895796406851211, 494759770188148741931]⟩,
  ⟨182013944029916253984850599290949064721089587458906809918552581277361, 3, [2, 2, 2, 2, 5, 7, 7, 71, 22063, 133633, 997940512199, 222268187453619875640733914738520122510113]⟩
]
private def verified4 : List ℕ := certs4.map Certificate.prime ++ verified3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certs4_ok : checkAll certs4 verified3 = true := by decide +kernel
private theorem verified4_prime : ∀ p ∈ verified4, Nat.Prime p :=
  checkAll_sound certs4 verified3 verified3_prime certs4_ok

private theorem certified {factors : List ℕ}
    (h : factors.all (fun p => verified4.contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply verified4_prime
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)

private def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

private theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMultiplier L pos i := by
  classical
  revert hprod; revert d; revert hL
  induction L with
  | nil =>
      intro hL d hprod
      refine ⟨Fin.elim0, ?_⟩
      intro i
      have hdiv : d i ∣ 1 := by
        simpa only [hprod, List.prod_nil] using (dvd_prod_of_mem d (mem_univ i))
      simpa [tokenMultiplier] using hdiv
  | cons q L ih =>
      intro hL d hprod
      have hq : q.Prime := hL q (by simp)
      have htailprime : ∀ t ∈ L, t.Prime := fun t ht => hL t (by simp [ht])
      have hqdiv : q ∣ ∏ i, d i := by
        rw [hprod, List.prod_cons]; exact dvd_mul_right q L.prod
      obtain ⟨a, _, ha⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
      obtain ⟨c, hc⟩ := ha
      let rest : ι → ℕ := fun i => if a = i then c else d i
      have hpoint (i : ι) : d i = (if a = i then q else 1) * rest i := by
        by_cases hai : a = i
        · subst i; simpa [rest] using hc
        · simp [rest, hai]
      have hsplit : (∏ i, d i) = q * ∏ i, rest i := by
        calc
          (∏ i, d i) = ∏ i, ((if a = i then q else 1) * rest i) :=
            prod_congr rfl fun i _ => hpoint i
          _ = (∏ i : ι, if a = i then q else 1) * ∏ i, rest i := prod_mul_distrib
          _ = q * ∏ i, rest i := by simp
      have hrest : (∏ i, rest i) = L.prod := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [← hsplit, hprod, List.prod_cons]
      obtain ⟨pos, hpos⟩ := ih htailprime rest hrest
      refine ⟨Fin.cons a pos, ?_⟩
      intro i
      rw [hpoint i, hpos i]
      simp [tokenMultiplier, Fin.prod_univ_succ]

private inductive Tree where
  | nil
  | leaf (val : ℕ)
  | node (pivot : ℕ) (left right : Tree)

private def Tree.mem : Tree → ℕ → Bool
  | .nil, _ => false
  | .leaf v, x => x == v
  | .node p l r, x => if x < p then l.mem x else r.mem x

private def Tree.toList : Tree → List ℕ
  | .nil => []
  | .leaf v => [v]
  | .node _ l r => l.toList ++ r.toList

private theorem Tree.mem_toList : ∀ (t : Tree) (x : ℕ), t.mem x = true → x ∈ t.toList
  | .nil, _, h => by simp [Tree.mem] at h
  | .leaf v, x, h => by simp [Tree.mem] at h; simp [Tree.toList, h]
  | .node p l r, x, h => by
      simp only [Tree.mem] at h
      simp only [Tree.toList, List.mem_append]
      split at h
      · exact Or.inl (Tree.mem_toList l x h)
      · exact Or.inr (Tree.mem_toList r x h)

private def advance (M d x : ℕ) : ℕ := (d * x + M - 1) * ((M + 1) / 2) % M

private theorem advance_sound {M m p p' : ℕ} (hM : 1 < M) (hodd : M % 2 = 1)
    (hrec : 2 * p' + 1 = m * p) : p' % M = advance M (m % M) (p % M) := by
  unfold advance
  have h2 : (2 * ((M + 1) / 2)) % M = 1 := by
    have : 2 * ((M + 1) / 2) = M + 1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hM]
  have hprod : (m % M * (p % M) + M - 1) % M = (2 * p') % M := by
    have hsub : m % M * (p % M) + M - 1 = m % M * (p % M) + (M - 1) := by omega
    have hsub2 : m * p + M - 1 = m * p + (M - 1) := by omega
    have hstep : (m % M * (p % M) + (M - 1)) % M = (m * p + (M - 1)) % M := by
      rw [Nat.add_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hsub, hstep, ← hsub2, ← hrec]
    have : 2 * p' + 1 + M - 1 = 2 * p' + M := by omega
    rw [this, Nat.add_mod_right]
  rw [Nat.mul_mod, hprod, ← Nat.mul_mod, mul_comm 2 p', mul_assoc, Nat.mul_mod, h2, mul_one, Nat.mod_mod]

private theorem unit_ne {M x : ℕ} (hM : 1 < M) (hodd : M % 2 = 1)
    (hx : x < M) (hne : x ≠ M - 1) : advance M 1 x ≠ M - 1 := by
  intro h
  have h2 : (2 * ((M + 1) / 2)) % M = 1 := by
    have : 2 * ((M + 1) / 2) = M + 1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hM]
  have hlhs : 2 * advance M 1 x % M = (1 * x + M - 1) % M := by
    unfold advance
    rw [Nat.mul_mod_mod, ← mul_assoc, mul_comm 2, mul_assoc, Nat.mul_mod, h2, mul_one, Nat.mod_mod]
  rw [h] at hlhs
  have hrhs : 2 * (M - 1) % M = M - 2 := by
    have : 2 * (M - 1) = M + (M - 2) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hrhs] at hlhs
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · simp only [mul_zero, zero_add] at hlhs
    rw [Nat.mod_eq_of_lt (by omega)] at hlhs
    omega
  · have : 1 * x + M - 1 = M + (x - 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hlhs
    omega

private def run {q : ℕ} (m : ZMod q) : ℕ → ZMod q → Bool
  | 0, x => x != 0
  | k + 1, x => x != 0 && run m k ((x - 1) * m)

private theorem run_sound {q : ℕ} (m : ZMod q) (f : ℕ → ZMod q) (k : ℕ)
    (hl : ∀ i, f i ≠ 0) (h : ∀ j < k, f (j + 1) = (f j - 1) * m) :
    run m k (f 0) = true := by
  induction k generalizing f with
  | zero => simp [run, hl 0]
  | succ k ih =>
    simp only [run, Bool.and_eq_true, bne_iff_ne, ne_eq, hl 0, not_false_eq_true, true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i + 1)) (fun i => hl _) (fun j hj => h (j + 1) (by omega))

private theorem run3_base : ∀ x : ZMod 3, run 2 17 x = true → x = 2 := by decide
private theorem run5_base : ∀ x : ZMod 5, run 3 17 x = true → x = 4 := by decide
private theorem run11_base : ∀ x : ZMod 11, run 6 17 x = true → x = 10 := by decide
private theorem run13_base : ∀ x : ZMod 13, run 7 17 x = true → x = 12 := by decide
private theorem run19_base : ∀ x : ZMod 19, run 10 17 x = true → x = 18 := by decide

private theorem unit_window_start {r : ℕ} (hr : 119 ≤ r) (p d : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i)
    (hrec : ∀ i, 2 * p ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ + 1 = d i * p i)
    (pos : Fin 6 → Fin r)
    (hunit : ∀ i, (∀ j : Fin 6, pos j ≠ i) → d i = 1) :
    ∃ start : Fin r,
      p start % 3 = 2 ∧ p start % 5 = 4 ∧ p start % 11 = 10 ∧
      p start % 13 = 12 ∧ p start % 19 = 18 := by
  have hblock : ∃ b : Fin 7, ∀ j : Fin 6, (pos j).val / 17 ≠ b.val := by
    by_contra hall
    push Not at hall
    choose g hg using hall
    have hcard : Fintype.card (Fin 6) < Fintype.card (Fin 7) := by decide
    have hinj : Injective g := by
      intro a b hab
      apply Fin.ext
      rw [← hg a, hab, hg b]
    have hle := Fintype.card_le_of_injective g hinj
    omega
  obtain ⟨b, hb⟩ := hblock
  let start : Fin r := ⟨17 * b.val, by omega⟩
  refine ⟨start, ?_⟩
  have hforce (q : ℕ) (inv2 : ZMod q) (hq : q.Prime) (hq20 : q < 20)
      (hinv : (2 : ZMod q) * inv2 = 1)
      (hrun : ∀ x : ZMod q, run inv2 17 x = true → x = (q - 1 : ℕ)) :
      p start % q = q - 1 := by
    let f : ℕ → ZMod q := fun k => (p ⟨(start.val + k) % r, Nat.mod_lt _ (by omega)⟩ : ZMod q)
    have hnz : ∀ k, f k ≠ 0 := by
      intro k hk
      have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hk
      have heq := (Nat.prime_dvd_prime_iff_eq hq (hp _).1).mp hdiv
      have hlt : q < 2 ^ (r - 1) := by
        calc q < 2 ^ 5 := by omega
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (hlt.trans (hp _).2).ne heq
    have hstep : ∀ k < 17, f (k + 1) = (f k - 1) * inv2 := by
      intro k hk
      let idx : Fin r := ⟨17 * b.val + k, by omega⟩
      have hdi : d idx = 1 := by
        apply hunit idx
        intro j hj
        apply hb j
        have := congrArg Fin.val hj
        dsimp [idx] at this
        omega
      have hr1 := hrec idx
      rw [hdi, one_mul] at hr1
      have he := congrArg (Nat.cast : ℕ → ZMod q) hr1
      push_cast at he
      have idx1 : (⟨(start.val + k) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = idx := by
        apply Fin.ext; dsimp [start, idx]; exact Nat.mod_eq_of_lt (by omega)
      let nxt : Fin r := ⟨(idx.val + 1) % r, Nat.mod_lt _ (by omega)⟩
      have idx2 : (⟨(start.val + (k + 1)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = nxt := by
        apply Fin.ext; dsimp [start, idx, nxt]; simp [Nat.add_assoc]
      change (p ⟨(start.val + (k + 1)) % r, _⟩ : ZMod q) = ((p ⟨(start.val + k) % r, _⟩ : ZMod q) - 1) * inv2
      rw [idx1, idx2]
      have : (2 : ZMod q) * (p nxt : ZMod q) = (p idx : ZMod q) - 1 :=
        eq_sub_of_add_eq he
      calc (p nxt : ZMod q)
          = 1 * (p nxt : ZMod q) := (one_mul _).symm
        _ = ((2 : ZMod q) * inv2) * (p nxt : ZMod q) := by rw [hinv]
        _ = ((2 : ZMod q) * (p nxt : ZMod q)) * inv2 := by ring
        _ = ((p idx : ZMod q) - 1) * inv2 := by rw [this]
    have hres : (p start : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      have := hrun (f 0) (run_sound inv2 f 17 hnz hstep)
      simpa [f, Nat.mod_eq_of_lt start.isLt] using this
    have hmod := (ZMod.natCast_eq_natCast_iff' (p start) (q - 1) q).mp hres
    have hq1 : q - 1 < q := Nat.sub_lt hq.pos Nat.one_pos
    simpa [Nat.mod_eq_of_lt hq1] using hmod
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hforce 3 2 (by decide) (by decide) (by decide) run3_base
  · exact hforce 5 3 (by decide) (by decide) (by decide) run5_base
  · exact hforce 11 6 (by decide) (by decide) (by decide) run11_base
  · exact hforce 13 7 (by decide) (by decide) (by decide) run13_base
  · exact hforce 19 10 (by decide) (by decide) (by decide) run19_base

private def maskOf (f : Fin 6 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
  (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0)

private theorem maskOf_lt (f : Fin 6 → Bool) : maskOf f < 64 := by
  unfold maskOf
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> decide

private theorem maskOf_testBit (f : Fin 6 → Bool) (j : Fin 6) :
    (maskOf f).testBit j.val = f j := by
  unfold maskOf
  have hgen : ∀ (a0 a1 a2 a3 a4 a5 : Bool) (i : Fin 6),
      ((if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
       (if a3 then 8 else 0) + (if a4 then 16 else 0) + (if a5 then 32 else 0)).testBit i.val =
      match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 := by
    decide +kernel
  have := hgen (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) j
  fin_cases j <;> exact this

private theorem maskOf_disjoint (f g : Fin 6 → Bool) (h : ∀ j, ¬ (f j = true ∧ g j = true)) :
    (maskOf f + maskOf g) &&& maskOf f = maskOf f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 6
  · have hsum : (maskOf f + maskOf g) = maskOf (fun j => f j || g j) := by
      have s (j : Fin 6) (w : ℕ) :
          (if f j then w else 0) + (if g j then w else 0) = (if (f j || g j) then w else 0) := by
        have hj := h j; cases hf : f j <;> cases hg : g j <;> simp_all
      unfold maskOf
      have h0 := s 0 1; have h1 := s 1 2; have h2 := s 2 4
      have h3 := s 3 8; have h4 := s 4 16; have h5 := s 5 32
      dsimp only
      omega
    rw [hsum]
    have hf := maskOf_testBit f ⟨i, hi⟩
    have hfg := maskOf_testBit (fun j => f j || g j) ⟨i, hi⟩
    dsimp only at hf hfg
    rw [hf, hfg]
    cases f ⟨i, hi⟩ <;> simp
  · have hlt : maskOf f < 2 ^ i := lt_of_lt_of_le (maskOf_lt f) (by change 2 ^ 6 ≤ 2 ^ i; exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_false_of_lt hlt, Bool.and_false]

private def subMasks (m : ℕ) : List ℕ := (List.range 64).filter (fun d => (m &&& d) == d)

private theorem mem_subMasks {m d : ℕ} (hd : d < 64) (h : m &&& d = d) :
    d ∈ subMasks m := by
  simp [subMasks, hd, h]

private def subProd (ps : List ℕ) (M mask : ℕ) : ℕ :=
  ((if mask.testBit 0 then ps.getD 0 1 % M else 1) *
   (if mask.testBit 1 then ps.getD 1 1 % M else 1) *
   (if mask.testBit 2 then ps.getD 2 1 % M else 1) *
   (if mask.testBit 3 then ps.getD 3 1 % M else 1) *
   (if mask.testBit 4 then ps.getD 4 1 % M else 1) *
   (if mask.testBit 5 then ps.getD 5 1 % M else 1)) % M

private theorem tokenMultiplier_mod_eq_subProd {r : ℕ} (ps : List ℕ) (hlen : ps.length = 6)
    (pos : Fin ps.length → Fin r) (i : Fin r) (M : ℕ) (f : Fin 6 → Bool)
    (hf : ∀ j : Fin 6, f j = decide (pos ⟨j.val, by omega⟩ = i)) :
    tokenMultiplier ps pos i % M = subProd ps M (maskOf f) := by
  unfold tokenMultiplier subProd
  have htb0 : (maskOf f).testBit 0 = decide (pos ⟨0, by omega⟩ = i) := (maskOf_testBit f 0).trans (hf 0)
  have htb1 : (maskOf f).testBit 1 = decide (pos ⟨1, by omega⟩ = i) := (maskOf_testBit f 1).trans (hf 1)
  have htb2 : (maskOf f).testBit 2 = decide (pos ⟨2, by omega⟩ = i) := (maskOf_testBit f 2).trans (hf 2)
  have htb3 : (maskOf f).testBit 3 = decide (pos ⟨3, by omega⟩ = i) := (maskOf_testBit f 3).trans (hf 3)
  have htb4 : (maskOf f).testBit 4 = decide (pos ⟨4, by omega⟩ = i) := (maskOf_testBit f 4).trans (hf 4)
  have htb5 : (maskOf f).testBit 5 = decide (pos ⟨5, by omega⟩ = i) := (maskOf_testBit f 5).trans (hf 5)
  rw [htb0, htb1, htb2, htb3, htb4, htb5]
  have he : (∏ j : Fin ps.length, if pos j = i then ps[j] else 1) =
      ∏ j : Fin 6, if pos ⟨j.val, by omega⟩ = i then ps.getD j.val 1 else 1 := by
    refine Fintype.prod_equiv (finCongr hlen) _ _ fun j => ?_
    have hj : j.val < ps.length := j.isLt
    simp [finCongr, List.getD_eq_getElem?_getD]
  rw [he, Fin.prod_univ_six]
  have hterm (P : Prop) [Decidable P] (v : ℕ) :
      (if P then v % M else 1) % M = (if P then v else 1) % M := by
    by_cases hP : P <;> simp [hP]
  simp only [show (0 : Fin 6).val = 0 from rfl, show (1 : Fin 6).val = 1 from rfl,
    show (2 : Fin 6).val = 2 from rfl, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
    decide_eq_true_eq, Nat.mul_mod, Nat.mod_mod, hterm]

private def closedMask (M : ℕ) (liveFn : ℕ → Bool) (spFn : ℕ → ℕ) (treeFn : ℕ → Tree) (m : ℕ) : Bool :=
  (treeFn m).toList.all fun x =>
    (subMasks m).all fun d =>
      let nx := advance M (spFn d) x
      !liveFn nx || (if m - d = 0 then decide (nx ≠ M - 1) else (treeFn (m - d)).mem nx)

private theorem offset_mod_iff {r a b k : ℕ} (ha : a < r) (hb : b < r) (hk : k < r) :
    (a + r - b) % r = k ↔ a = (b + k) % r := by
  have hbk_mod : (b + k) % r = if b + k < r then b + k else b + k - r := by
    split_ifs with hbk
    · exact Nat.mod_eq_of_lt hbk
    · have heq : b + k = (b + k - r) + r := by omega
      calc (b + k) % r = ((b + k - r) + r) % r := congrArg (· % r) heq
        _ = (b + k - r) % r := Nat.add_mod_right _ _
        _ = b + k - r := Nat.mod_eq_of_lt (by omega)
  rw [hbk_mod]
  by_cases hab : b ≤ a
  · have h1 : (a + r - b) % r = a - b := by
      have heq : a + r - b = (a - b) + r := by omega
      calc (a + r - b) % r = ((a - b) + r) % r := congrArg (· % r) heq
        _ = (a - b) % r := Nat.add_mod_right _ _
        _ = a - b := Nat.mod_eq_of_lt (by omega)
    rw [h1]; split_ifs <;> omega
  · have h1 : (a + r - b) % r = a + r - b := Nat.mod_eq_of_lt (by omega)
    rw [h1]; split_ifs <;> omega

private theorem dvd_succ_of_mod_eq_pred {x q : ℕ} (hq : 0 < q) (h : x % q = q - 1) : q ∣ x + 1 :=
  ⟨x / q + 1, by
    have hd := Nat.div_add_mod x q
    rw [h] at hd
    rw [mul_add, mul_one]
    omega⟩

private theorem mod_eq_pred_of_dvd_succ {x M : ℕ} (hM : 1 < M) (hd : M ∣ x + 1) : x % M = M - 1 := by
  obtain ⟨k, hk⟩ := hd
  have hk1 : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    subst this; simp at hk
  have hx : x = (M - 1) + M * (k - 1) := by
    have : M * k = M + M * (k - 1) := by
      rw [← mul_one_add, Nat.add_sub_of_le hk1]
    omega
  rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem walk_impossible {r : ℕ} (hr : 119 ≤ r)
    (ps : List ℕ) (hlen : ps.length = 6) (hprod : ps.prod = 2 ^ r + 1)
    (hp_cert : ∀ p ∈ ps, Nat.Prime p)
    (M : ℕ) (hM : 1 < M) (hodd : M % 2 = 1) (hMle : M ≤ 40755)
    (liveFn : ℕ → Bool)
    (hlive : ∀ x, (x % 3 ≠ 0 ∧ x % 5 ≠ 0 ∧ x % 11 ≠ 0 ∧ x % 13 ≠ 0 ∧ x % 19 ≠ 0) → liveFn (x % M) = true)
    (spFn : ℕ → ℕ) (hsp : ∀ m < 64, spFn m = subProd ps M m)
    (treeFn : ℕ → Tree)
    (hinit : (treeFn 63).mem (M - 1) = true)
    (hbase : ∀ x, x % 3 = 2 → x % 5 = 4 → x % 11 = 10 → x % 13 = 12 → x % 19 = 18 → x % M = M - 1)
    (hclosed : ∀ m, 1 ≤ m → m < 64 → closedMask M liveFn spFn treeFn m = true)
    {n : ℕ} (hs : Squarefree n) (hcard : n.primeFactors.card = r) : OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p, d, hp, hrec, hd⟩ := squarefree_cycle hs ha hcard (by omega)
  rw [← hprod] at hd
  obtain ⟨pos, hpos⟩ := allocate_prime_tokens ps hp_cert d hd
  have hunit : ∀ i, (∀ j : Fin 6, pos ⟨j.val, by omega⟩ ≠ i) → d i = 1 := by
    intro i hi
    rw [hpos i]
    unfold tokenMultiplier
    apply Finset.prod_eq_one
    intro j _
    have : pos j ≠ i := hi ⟨j.val, by omega⟩
    simp [this]
  obtain ⟨start, h3, h5, h11, h13, h19⟩ := unit_window_start hr p d hp hrec (fun j => pos ⟨j.val, by omega⟩) hunit
  have hstart_mod : p start % M = M - 1 := hbase (p start) h3 h5 h11 h13 h19
  let off : Fin 6 → ℕ := fun j => ((pos ⟨j.val, by omega⟩).val + r - start.val) % r
  have hoff_lt : ∀ j, off j < r := fun j => Nat.mod_lt _ (by omega)
  let remF : ℕ → Fin 6 → Bool := fun k j => decide (k ≤ off j)
  let stepF : ℕ → Fin 6 → Bool := fun k j => decide (off j = k)
  have hrem0 : maskOf (remF 0) = 63 := by
    have : ∀ j, remF 0 j = true := fun j => by simp [remF]
    simp [maskOf, this]
  have hremr : maskOf (remF r) = 0 := by
    have : ∀ j, remF r j = false := fun j => by simp [remF, not_le_of_gt (hoff_lt j)]
    simp [maskOf, this]
  have hstep_eq : ∀ k < r, maskOf (remF k) = maskOf (stepF k) + maskOf (remF (k + 1)) := by
    intro k _
    have hsplit : ∀ j : Fin 6, (if remF k j then 2 ^ j.val else 0) = (if stepF k j then 2 ^ j.val else 0) + (if remF (k + 1) j then 2 ^ j.val else 0) := by
      intro j; simp only [remF, stepF]; by_cases h1 : off j = k <;> by_cases h2 : k ≤ off j <;> simp [h1, h2] <;> omega
    have s0 := hsplit 0; have s1 := hsplit 1; have s2 := hsplit 2
    have s3 := hsplit 3; have s4 := hsplit 4; have s5 := hsplit 5
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one] at s0 s1 s2 s3 s4 s5
    norm_num at s2 s3 s4 s5
    unfold maskOf
    rw [s0, s1, s2, s3, s4, s5]
    ring
  have hpos_eq : ∀ k (hk : k < r) (j : Fin 6),
      stepF k j = decide (pos ⟨j.val, by omega⟩ = ⟨(start.val + k) % r, Nat.mod_lt _ (by omega)⟩) := by
    intro k hk j
    apply Bool.eq_iff_iff.mpr
    simp only [stepF, decide_eq_true_eq, Fin.ext_iff, off]
    exact offset_mod_iff (pos ⟨j.val, by omega⟩).isLt start.isLt hk
  have hnz_mod : ∀ i (q : ℕ), q.Prime → q < 20 → p i % q ≠ 0 := by
    intro i q hq hq20 h0
    have hdiv : q ∣ p i := Nat.dvd_of_mod_eq_zero h0
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hp i).1).mp hdiv
    have hlt : q < 2 ^ (r - 1) := lt_of_lt_of_le (by omega : q < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
    exact (hlt.trans (hp i).2).ne heq
  have hinv : ∀ k ≤ r, let m := maskOf (remF k); let x := p ⟨(start.val + k) % r, Nat.mod_lt _ (by omega)⟩ % M;
      if m = 0 then x ≠ M - 1 else (treeFn m).mem x = true := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      rw [hrem0]
      have heq0 : (⟨(start.val + 0) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = start := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt start.isLt]
      rw [heq0, hstart_mod]
      simpa using hinit
    | succ k ih =>
      have ihk := ih (by omega)
      dsimp only at ihk ⊢
      let idx : Fin r := ⟨(start.val + k) % r, Nat.mod_lt _ (by omega)⟩
      let idx' : Fin r := ⟨(start.val + (k + 1)) % r, Nat.mod_lt _ (by omega)⟩
      have hidx_eq : idx' = ⟨(idx.val + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [idx, idx']; simp [Nat.add_assoc, Nat.mod_add_mod]
      have hstep_rec : 2 * p idx' + 1 = d idx * p idx := by rw [hidx_eq]; exact hrec idx
      have hnx_eq : p idx' % M = advance M (d idx % M) (p idx % M) := advance_sound hM hodd hstep_rec
      have hdm : d idx % M = spFn (maskOf (stepF k)) := by
        rw [hpos idx, tokenMultiplier_mod_eq_subProd ps hlen pos idx M (stepF k) (hpos_eq k (by omega)), hsp _ (maskOf_lt _)]
      have hsplit := hstep_eq k (by omega)
      by_cases hm0 : maskOf (remF k) = 0
      · have hs0 : maskOf (stepF k) = 0 := (Nat.add_eq_zero_iff.mp (by rw [← hsplit, hm0])).1
        have hnr0 : maskOf (remF (k + 1)) = 0 := (Nat.add_eq_zero_iff.mp (by rw [← hsplit, hm0])).2
        rw [if_pos hm0] at ihk
        rw [if_pos hnr0]
        rw [hnx_eq, hdm, hs0, hsp 0 (by decide)]
        have hsp0 : subProd ps M 0 = 1 := by simp [subProd, Nat.mod_eq_of_lt hM]
        rw [hsp0]
        exact unit_ne hM hodd (Nat.mod_lt _ (by omega)) ihk
      · rw [if_neg hm0] at ihk
        have hcl := hclosed (maskOf (remF k)) (by omega) (maskOf_lt _)
        have hxmem : p idx % M ∈ (treeFn (maskOf (remF k))).toList := Tree.mem_toList _ _ ihk
        have hsub : maskOf (remF k) &&& maskOf (stepF k) = maskOf (stepF k) := by
          rw [hsplit]
          exact maskOf_disjoint (stepF k) (remF (k + 1)) (fun j ⟨h1, h2⟩ => by simp [stepF, remF] at h1 h2; omega)
        have hsubmem : maskOf (stepF k) ∈ subMasks (maskOf (remF k)) := mem_subMasks (maskOf_lt _) hsub
        simp only [closedMask, List.all_eq_true] at hcl
        have hrow := hcl (p idx % M) hxmem (maskOf (stepF k)) hsubmem
        have hlx : liveFn (p idx' % M) = true := hlive (p idx') ⟨hnz_mod _ 3 (by decide) (by decide), hnz_mod _ 5 (by decide) (by decide), hnz_mod _ 11 (by decide) (by decide), hnz_mod _ 13 (by decide) (by decide), hnz_mod _ 19 (by decide) (by decide)⟩
        rw [← hdm, ← hnx_eq] at hrow
        have hdiff : maskOf (remF k) - maskOf (stepF k) = maskOf (remF (k + 1)) := by
          rw [hsplit, Nat.add_sub_cancel_left]
        rw [hdiff, hlx] at hrow
        simp only [Bool.not_true, Bool.false_or] at hrow
        by_cases hnr : maskOf (remF (k + 1)) = 0
        · rw [if_pos hnr] at hrow ⊢
          exact decide_eq_true_eq.mp hrow
        · rw [if_neg hnr] at hrow ⊢
          exact hrow
  have hfin := hinv r le_rfl
  dsimp only at hfin
  rw [hremr, if_pos rfl] at hfin
  have heqr : (⟨(start.val + r) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = start := by
    apply Fin.ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt start.isLt]
  rw [heqr, hstart_mod] at hfin
  exact hfin rfl

namespace Case305
private def ps : List ℕ := [3, 11, 331841, 768614336404564651, 31347559232075126851, 247054336699552168887961800292921715571154497761]
private theorem hprod : ps.prod = 2 ^ 305 + 1 := by decide +kernel
private theorem hcert : ∀ p ∈ ps, Nat.Prime p := certified (by decide +kernel)
private def liveFn (x : ℕ) : Bool := decide (x % 3 ≠ 0) && decide (x % 5 ≠ 0)
private def spFn : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 11
  | 3 => 3
  | 4 => 11
  | 5 => 3
  | 6 => 1
  | 7 => 3
  | 8 => 1
  | 9 => 3
  | 10 => 11
  | 11 => 3
  | 12 => 11
  | 13 => 3
  | 14 => 1
  | 15 => 3
  | 16 => 1
  | 17 => 3
  | 18 => 11
  | 19 => 3
  | 20 => 11
  | 21 => 3
  | 22 => 1
  | 23 => 3
  | 24 => 1
  | 25 => 3
  | 26 => 11
  | 27 => 3
  | 28 => 11
  | 29 => 3
  | 30 => 1
  | 31 => 3
  | 32 => 11
  | 33 => 3
  | 34 => 1
  | 35 => 3
  | 36 => 1
  | 37 => 3
  | 38 => 11
  | 39 => 3
  | 40 => 11
  | 41 => 3
  | 42 => 1
  | 43 => 3
  | 44 => 1
  | 45 => 3
  | 46 => 11
  | 47 => 3
  | 48 => 11
  | 49 => 3
  | 50 => 1
  | 51 => 3
  | 52 => 1
  | 53 => 3
  | 54 => 11
  | 55 => 3
  | 56 => 11
  | 57 => 3
  | 58 => 1
  | 59 => 3
  | 60 => 1
  | 61 => 3
  | 62 => 11
  | 63 => 3
  | _ => 1
private theorem hsp : ∀ m < 64, spFn m = subProd ps 15 m := by decide +kernel
private def t2 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t3 : Tree := .leaf 14
private def t4 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t5 : Tree := .leaf 14
private def t6 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t8 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t10 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t11 : Tree := .leaf 14
private def t12 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t13 : Tree := .leaf 14
private def t14 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t16 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t18 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t19 : Tree := .leaf 14
private def t20 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t21 : Tree := .leaf 14
private def t22 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t24 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t26 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t27 : Tree := .leaf 14
private def t28 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t29 : Tree := .leaf 14
private def t30 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t32 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t33 : Tree := .leaf 14
private def t34 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t36 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t38 : Tree := .leaf 13
private def t39 : Tree := .leaf 14
private def t40 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t41 : Tree := .leaf 14
private def t42 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t44 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t46 : Tree := .leaf 13
private def t47 : Tree := .leaf 14
private def t48 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t49 : Tree := .leaf 14
private def t50 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t52 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t54 : Tree := .leaf 13
private def t55 : Tree := .leaf 14
private def t56 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t57 : Tree := .leaf 14
private def t58 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t60 : Tree := .node 13 (.leaf 11) (.leaf 13)
private def t62 : Tree := .leaf 13
private def t63 : Tree := .leaf 14
private def treeFn : ℕ → Tree
  | 2 => t2
  | 3 => t3
  | 4 => t4
  | 5 => t5
  | 6 => t6
  | 8 => t8
  | 10 => t10
  | 11 => t11
  | 12 => t12
  | 13 => t13
  | 14 => t14
  | 16 => t16
  | 18 => t18
  | 19 => t19
  | 20 => t20
  | 21 => t21
  | 22 => t22
  | 24 => t24
  | 26 => t26
  | 27 => t27
  | 28 => t28
  | 29 => t29
  | 30 => t30
  | 32 => t32
  | 33 => t33
  | 34 => t34
  | 36 => t36
  | 38 => t38
  | 39 => t39
  | 40 => t40
  | 41 => t41
  | 42 => t42
  | 44 => t44
  | 46 => t46
  | 47 => t47
  | 48 => t48
  | 49 => t49
  | 50 => t50
  | 52 => t52
  | 54 => t54
  | 55 => t55
  | 56 => t56
  | 57 => t57
  | 58 => t58
  | 60 => t60
  | 62 => t62
  | 63 => t63
  | _ => .nil
private theorem hinit : (treeFn 63).mem 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c2 : closedMask 15 liveFn spFn treeFn 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c3 : closedMask 15 liveFn spFn treeFn 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c4 : closedMask 15 liveFn spFn treeFn 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c5 : closedMask 15 liveFn spFn treeFn 5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c6 : closedMask 15 liveFn spFn treeFn 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c8 : closedMask 15 liveFn spFn treeFn 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c10 : closedMask 15 liveFn spFn treeFn 10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c11 : closedMask 15 liveFn spFn treeFn 11 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c12 : closedMask 15 liveFn spFn treeFn 12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c13 : closedMask 15 liveFn spFn treeFn 13 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c14 : closedMask 15 liveFn spFn treeFn 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c16 : closedMask 15 liveFn spFn treeFn 16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c18 : closedMask 15 liveFn spFn treeFn 18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c19 : closedMask 15 liveFn spFn treeFn 19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c20 : closedMask 15 liveFn spFn treeFn 20 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c21 : closedMask 15 liveFn spFn treeFn 21 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c22 : closedMask 15 liveFn spFn treeFn 22 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c24 : closedMask 15 liveFn spFn treeFn 24 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c26 : closedMask 15 liveFn spFn treeFn 26 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c27 : closedMask 15 liveFn spFn treeFn 27 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c28 : closedMask 15 liveFn spFn treeFn 28 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c29 : closedMask 15 liveFn spFn treeFn 29 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c30 : closedMask 15 liveFn spFn treeFn 30 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c32 : closedMask 15 liveFn spFn treeFn 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c33 : closedMask 15 liveFn spFn treeFn 33 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c34 : closedMask 15 liveFn spFn treeFn 34 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c36 : closedMask 15 liveFn spFn treeFn 36 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c38 : closedMask 15 liveFn spFn treeFn 38 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c39 : closedMask 15 liveFn spFn treeFn 39 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c40 : closedMask 15 liveFn spFn treeFn 40 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c41 : closedMask 15 liveFn spFn treeFn 41 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c42 : closedMask 15 liveFn spFn treeFn 42 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c44 : closedMask 15 liveFn spFn treeFn 44 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c46 : closedMask 15 liveFn spFn treeFn 46 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c47 : closedMask 15 liveFn spFn treeFn 47 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c48 : closedMask 15 liveFn spFn treeFn 48 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c49 : closedMask 15 liveFn spFn treeFn 49 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c50 : closedMask 15 liveFn spFn treeFn 50 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c52 : closedMask 15 liveFn spFn treeFn 52 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c54 : closedMask 15 liveFn spFn treeFn 54 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c55 : closedMask 15 liveFn spFn treeFn 55 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c56 : closedMask 15 liveFn spFn treeFn 56 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c57 : closedMask 15 liveFn spFn treeFn 57 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c58 : closedMask 15 liveFn spFn treeFn 58 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c60 : closedMask 15 liveFn spFn treeFn 60 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c62 : closedMask 15 liveFn spFn treeFn 62 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c63 : closedMask 15 liveFn spFn treeFn 63 = true := by decide +kernel
private theorem hclosed : ∀ m, 1 ≤ m → m < 64 → closedMask 15 liveFn spFn treeFn m = true := by
  intro m hm1 hm64
  interval_cases m
  · rfl
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · rfl
  · exact c8
  · rfl
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · rfl
  · exact c16
  · rfl
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · rfl
  · exact c24
  · rfl
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · rfl
  · exact c32
  · exact c33
  · exact c34
  · rfl
  · exact c36
  · rfl
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · rfl
  · exact c44
  · rfl
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · rfl
  · exact c52
  · rfl
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · rfl
  · exact c60
  · rfl
  · exact c62
  · exact c63
private theorem hbase : ∀ x, x % 3 = 2 → x % 5 = 4 → x % 11 = 10 → x % 13 = 12 → x % 19 = 18 → x % 15 = 14 := by
  intro x h3 h5 _ _ _
  have d3 : 3 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h3
  have d5 : 5 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h5
  exact mod_eq_pred_of_dvd_succ (by decide) ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd d3 d5)
theorem solve {n : ℕ} (hs : Squarefree n) (hcard : n.primeFactors.card = 305) : OeisA245211.a n ≠ n :=
  walk_impossible (by decide) ps rfl hprod hcert 15 (by decide) (by decide) (by decide)
    liveFn (by intro x ⟨h3, h5, h11, h13, h19⟩; simp only [liveFn, Bool.and_eq_true, decide_eq_true_eq]; rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 15)]; rw [Nat.mod_mod_of_dvd x (by decide : 5 ∣ 15)]; simp_all)
    spFn hsp treeFn hinit hbase hclosed hs hcard
end Case305

namespace Case265
private def ps : List ℕ := [3, 11, 107, 28059810762433, 593783678966863030035641, 1007715965875748226745472989687556259131]
private theorem hprod : ps.prod = 2 ^ 265 + 1 := by decide +kernel
private theorem hcert : ∀ p ∈ ps, Nat.Prime p := certified (by decide +kernel)
private def liveFn (x : ℕ) : Bool := decide (x % 3 ≠ 0) && decide (x % 5 ≠ 0) && decide (x % 11 ≠ 0)
private def spFn : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 11
  | 3 => 33
  | 4 => 107
  | 5 => 156
  | 6 => 22
  | 7 => 66
  | 8 => 43
  | 9 => 129
  | 10 => 143
  | 11 => 99
  | 12 => 146
  | 13 => 108
  | 14 => 121
  | 15 => 33
  | 16 => 86
  | 17 => 93
  | 18 => 121
  | 19 => 33
  | 20 => 127
  | 21 => 51
  | 22 => 77
  | 23 => 66
  | 24 => 68
  | 25 => 39
  | 26 => 88
  | 27 => 99
  | 28 => 16
  | 29 => 48
  | 30 => 11
  | 31 => 33
  | 32 => 26
  | 33 => 78
  | 34 => 121
  | 35 => 33
  | 36 => 142
  | 37 => 96
  | 38 => 77
  | 39 => 66
  | 40 => 128
  | 41 => 54
  | 42 => 88
  | 43 => 99
  | 44 => 1
  | 45 => 3
  | 46 => 11
  | 47 => 33
  | 48 => 91
  | 49 => 108
  | 50 => 11
  | 51 => 33
  | 52 => 2
  | 53 => 6
  | 54 => 22
  | 55 => 66
  | 56 => 118
  | 57 => 24
  | 58 => 143
  | 59 => 99
  | 60 => 86
  | 61 => 93
  | 62 => 121
  | 63 => 33
  | _ => 1
private theorem hsp : ∀ m < 64, spFn m = subProd ps 165 m := by decide +kernel
private def t1 : Tree := .node 89 (.node 53 (.node 26 (.node 14 (.leaf 8) (.node 23 (.leaf 14) (.leaf 23))) (.node 38 (.node 29 (.leaf 26) (.leaf 29)) (.node 41 (.leaf 38) (.leaf 41)))) (.node 71 (.node 59 (.node 56 (.leaf 53) (.leaf 56)) (.node 68 (.leaf 59) (.leaf 68))) (.node 83 (.node 74 (.leaf 71) (.leaf 74)) (.node 86 (.leaf 83) (.leaf 86))))) (.node 128 (.node 104 (.node 98 (.leaf 89) (.node 101 (.leaf 98) (.leaf 101))) (.node 116 (.node 113 (.leaf 104) (.leaf 113)) (.node 119 (.leaf 116) (.leaf 119)))) (.node 149 (.node 134 (.node 131 (.leaf 128) (.leaf 131)) (.node 146 (.leaf 134) (.leaf 146))) (.node 161 (.node 158 (.leaf 149) (.leaf 158)) (.node 164 (.leaf 161) (.leaf 164)))))
private def t2 : Tree := .node 89 (.node 53 (.node 14 (.node 8 (.node 4 (.leaf 1) (.leaf 4)) (.node 13 (.leaf 8) (.leaf 13))) (.node 26 (.node 23 (.leaf 14) (.leaf 23)) (.node 29 (.leaf 26) (.node 41 (.leaf 29) (.leaf 41))))) (.node 61 (.node 58 (.node 56 (.leaf 53) (.leaf 56)) (.node 59 (.leaf 58) (.leaf 59))) (.node 73 (.node 68 (.leaf 61) (.leaf 68)) (.node 83 (.leaf 73) (.node 86 (.leaf 83) (.leaf 86)))))) (.node 119 (.node 103 (.node 98 (.node 91 (.leaf 89) (.leaf 91)) (.node 101 (.leaf 98) (.leaf 101))) (.node 113 (.node 106 (.leaf 103) (.leaf 106)) (.node 116 (.leaf 113) (.node 118 (.leaf 116) (.leaf 118))))) (.node 136 (.node 131 (.node 128 (.leaf 119) (.leaf 128)) (.node 133 (.leaf 131) (.leaf 133))) (.node 151 (.node 146 (.leaf 136) (.leaf 146)) (.node 161 (.leaf 151) (.node 163 (.leaf 161) (.leaf 163))))))
private def t4 : Tree := .node 86 (.node 46 (.node 26 (.node 14 (.node 4 (.leaf 1) (.leaf 4)) (.node 16 (.leaf 14) (.node 19 (.leaf 16) (.leaf 19)))) (.node 31 (.node 29 (.leaf 26) (.leaf 29)) (.node 34 (.leaf 31) (.node 41 (.leaf 34) (.leaf 41))))) (.node 64 (.node 56 (.node 49 (.leaf 46) (.leaf 49)) (.node 59 (.leaf 56) (.node 61 (.leaf 59) (.leaf 61)))) (.node 74 (.node 71 (.leaf 64) (.leaf 71)) (.node 76 (.leaf 74) (.node 79 (.leaf 76) (.leaf 79)))))) (.node 124 (.node 104 (.node 91 (.node 89 (.leaf 86) (.leaf 89)) (.node 94 (.leaf 91) (.node 101 (.leaf 94) (.leaf 101)))) (.node 109 (.node 106 (.leaf 104) (.leaf 106)) (.node 116 (.leaf 109) (.node 119 (.leaf 116) (.leaf 119))))) (.node 146 (.node 134 (.node 131 (.leaf 124) (.leaf 131)) (.node 136 (.leaf 134) (.node 139 (.leaf 136) (.leaf 139)))) (.node 151 (.node 149 (.leaf 146) (.leaf 149)) (.node 161 (.leaf 151) (.node 164 (.leaf 161) (.leaf 164))))))
private def t6 : Tree := .node 61 (.node 29 (.node 4 (.leaf 1) (.node 14 (.leaf 4) (.leaf 14))) (.node 34 (.node 31 (.leaf 29) (.leaf 31)) (.node 59 (.leaf 34) (.leaf 59)))) (.node 101 (.node 79 (.node 64 (.leaf 61) (.leaf 64)) (.node 89 (.leaf 79) (.leaf 89))) (.node 124 (.node 109 (.leaf 101) (.leaf 109)) (.node 136 (.leaf 124) (.leaf 136))))
private def t7 : Tree := .node 83 (.node 41 (.node 26 (.leaf 23) (.leaf 26)) (.node 53 (.leaf 41) (.node 56 (.leaf 53) (.leaf 56)))) (.node 128 (.node 98 (.leaf 83) (.node 113 (.leaf 98) (.leaf 113))) (.node 131 (.leaf 128) (.node 146 (.leaf 131) (.leaf 146))))
private def t8 : Tree := .node 76 (.node 34 (.node 16 (.node 8 (.node 4 (.leaf 1) (.leaf 4)) (.node 14 (.leaf 8) (.leaf 14))) (.node 26 (.node 19 (.leaf 16) (.leaf 19)) (.node 29 (.leaf 26) (.node 31 (.leaf 29) (.leaf 31))))) (.node 53 (.node 41 (.node 38 (.leaf 34) (.leaf 38)) (.node 46 (.leaf 41) (.node 49 (.leaf 46) (.leaf 49)))) (.node 61 (.node 59 (.leaf 53) (.leaf 59)) (.node 64 (.leaf 61) (.node 74 (.leaf 64) (.leaf 74)))))) (.node 106 (.node 89 (.node 83 (.node 79 (.leaf 76) (.leaf 79)) (.node 86 (.leaf 83) (.leaf 86))) (.node 94 (.node 91 (.leaf 89) (.leaf 91)) (.node 101 (.leaf 94) (.node 104 (.leaf 101) (.leaf 104))))) (.node 136 (.node 119 (.node 109 (.leaf 106) (.leaf 109)) (.node 124 (.leaf 119) (.node 134 (.leaf 124) (.leaf 134)))) (.node 149 (.node 139 (.leaf 136) (.leaf 139)) (.node 151 (.leaf 149) (.node 164 (.leaf 151) (.leaf 164))))))
private def t9 : Tree := .node 101 (.node 56 (.node 41 (.leaf 26) (.leaf 41)) (.node 71 (.leaf 56) (.node 86 (.leaf 71) (.leaf 86)))) (.node 131 (.node 116 (.leaf 101) (.leaf 116)) (.node 146 (.leaf 131) (.node 161 (.leaf 146) (.leaf 161))))
private def t10 : Tree := .node 74 (.node 34 (.node 19 (.node 14 (.leaf 8) (.leaf 14)) (.node 29 (.leaf 19) (.leaf 29))) (.node 61 (.node 59 (.leaf 34) (.leaf 59)) (.node 64 (.leaf 61) (.leaf 64)))) (.node 94 (.node 86 (.node 79 (.leaf 74) (.leaf 79)) (.node 89 (.leaf 86) (.leaf 89))) (.node 124 (.node 119 (.leaf 94) (.leaf 119)) (.node 128 (.leaf 124) (.node 146 (.leaf 128) (.leaf 146)))))
private def t12 : Tree := .node 101 (.node 56 (.node 28 (.node 26 (.leaf 13) (.leaf 26)) (.node 41 (.leaf 28) (.node 43 (.leaf 41) (.leaf 43)))) (.node 71 (.node 58 (.leaf 56) (.leaf 58)) (.node 73 (.leaf 71) (.node 86 (.leaf 73) (.leaf 86))))) (.node 133 (.node 116 (.node 103 (.leaf 101) (.leaf 103)) (.node 118 (.leaf 116) (.node 131 (.leaf 118) (.leaf 131)))) (.node 148 (.node 146 (.leaf 133) (.leaf 146)) (.node 161 (.leaf 148) (.node 163 (.leaf 161) (.leaf 163)))))
private def t14 : Tree := .node 103 (.node 28 (.leaf 13) (.node 43 (.leaf 28) (.leaf 43))) (.node 131 (.node 116 (.leaf 103) (.leaf 116)) (.node 133 (.leaf 131) (.leaf 133)))
private def t15 : Tree := .node 59 (.node 29 (.leaf 14) (.leaf 29)) (.node 89 (.leaf 59) (.node 119 (.leaf 89) (.leaf 119)))
private def t16 : Tree := .node 76 (.node 41 (.node 23 (.node 13 (.node 8 (.leaf 1) (.leaf 8)) (.node 14 (.leaf 13) (.node 19 (.leaf 14) (.leaf 19)))) (.node 29 (.node 26 (.leaf 23) (.node 28 (.leaf 26) (.leaf 28))) (.node 31 (.leaf 29) (.node 38 (.leaf 31) (.leaf 38))))) (.node 59 (.node 53 (.node 43 (.leaf 41) (.node 46 (.leaf 43) (.leaf 46))) (.node 56 (.leaf 53) (.node 58 (.leaf 56) (.leaf 58)))) (.node 71 (.node 61 (.leaf 59) (.node 68 (.leaf 61) (.leaf 68))) (.node 73 (.leaf 71) (.node 74 (.leaf 73) (.leaf 74)))))) (.node 118 (.node 98 (.node 86 (.node 83 (.leaf 76) (.leaf 83)) (.node 89 (.leaf 86) (.node 91 (.leaf 89) (.leaf 91)))) (.node 106 (.node 101 (.leaf 98) (.node 103 (.leaf 101) (.leaf 103))) (.node 113 (.leaf 106) (.node 116 (.leaf 113) (.leaf 116))))) (.node 146 (.node 131 (.node 119 (.leaf 118) (.node 128 (.leaf 119) (.leaf 128))) (.node 133 (.leaf 131) (.node 136 (.leaf 133) (.leaf 136)))) (.node 158 (.node 148 (.leaf 146) (.node 151 (.leaf 148) (.leaf 151))) (.node 161 (.leaf 158) (.node 163 (.leaf 161) (.leaf 163))))))
private def t18 : Tree := .node 98 (.node 53 (.node 26 (.node 23 (.leaf 8) (.leaf 23)) (.node 41 (.leaf 26) (.leaf 41))) (.node 68 (.node 56 (.leaf 53) (.leaf 56)) (.node 83 (.leaf 68) (.node 86 (.leaf 83) (.leaf 86))))) (.node 131 (.node 116 (.node 113 (.leaf 98) (.leaf 113)) (.node 128 (.leaf 116) (.leaf 128))) (.node 158 (.node 146 (.leaf 131) (.leaf 146)) (.node 161 (.leaf 158) (.node 163 (.leaf 161) (.leaf 163)))))
private def t19 : Tree := .leaf 164
private def t20 : Tree := .node 79 (.node 41 (.node 19 (.node 4 (.leaf 1) (.node 14 (.leaf 4) (.leaf 14))) (.node 31 (.node 29 (.leaf 19) (.leaf 29)) (.node 34 (.leaf 31) (.leaf 34)))) (.node 61 (.node 46 (.leaf 41) (.node 59 (.leaf 46) (.leaf 59))) (.node 74 (.node 64 (.leaf 61) (.leaf 64)) (.node 76 (.leaf 74) (.leaf 76))))) (.node 124 (.node 94 (.node 89 (.leaf 79) (.node 91 (.leaf 89) (.leaf 91))) (.node 109 (.node 104 (.leaf 94) (.leaf 104)) (.node 119 (.leaf 109) (.leaf 119)))) (.node 139 (.node 134 (.leaf 124) (.node 136 (.leaf 134) (.leaf 136))) (.node 149 (.node 146 (.leaf 139) (.leaf 146)) (.node 151 (.leaf 149) (.leaf 151)))))
private def t21 : Tree := .node 86 (.node 41 (.node 26 (.node 23 (.leaf 8) (.leaf 23)) (.node 38 (.leaf 26) (.leaf 38))) (.node 56 (.node 53 (.leaf 41) (.leaf 53)) (.node 68 (.leaf 56) (.node 83 (.leaf 68) (.leaf 83))))) (.node 128 (.node 101 (.node 98 (.leaf 86) (.leaf 98)) (.node 113 (.leaf 101) (.node 116 (.leaf 113) (.leaf 116)))) (.node 146 (.node 131 (.leaf 128) (.leaf 131)) (.node 158 (.leaf 146) (.node 161 (.leaf 158) (.leaf 161)))))
private def t22 : Tree := .node 89 (.node 29 (.leaf 14) (.node 59 (.leaf 29) (.leaf 59))) (.node 119 (.leaf 89) (.node 131 (.leaf 119) (.leaf 131)))
private def t24 : Tree := .node 79 (.node 38 (.node 19 (.node 14 (.leaf 8) (.leaf 14)) (.node 29 (.leaf 19) (.node 34 (.leaf 29) (.leaf 34)))) (.node 59 (.node 46 (.leaf 38) (.node 49 (.leaf 46) (.leaf 49))) (.node 64 (.leaf 59) (.node 74 (.leaf 64) (.leaf 74))))) (.node 109 (.node 94 (.node 86 (.leaf 79) (.node 89 (.leaf 86) (.leaf 89))) (.node 101 (.leaf 94) (.node 104 (.leaf 101) (.leaf 104)))) (.node 134 (.node 119 (.leaf 109) (.node 124 (.leaf 119) (.leaf 124))) (.node 139 (.leaf 134) (.node 149 (.leaf 139) (.leaf 149)))))
private def t26 : Tree := .node 74 (.node 34 (.node 29 (.leaf 14) (.leaf 29)) (.node 59 (.leaf 34) (.leaf 59))) (.node 119 (.node 89 (.leaf 74) (.leaf 89)) (.node 134 (.leaf 119) (.node 149 (.leaf 134) (.leaf 149))))
private def t28 : Tree := .node 71 (.node 28 (.node 26 (.leaf 13) (.leaf 26)) (.node 43 (.leaf 28) (.node 58 (.leaf 43) (.leaf 58)))) (.node 118 (.node 73 (.leaf 71) (.node 103 (.leaf 73) (.leaf 103))) (.node 133 (.leaf 118) (.node 148 (.leaf 133) (.leaf 148))))
private def t29 : Tree := .node 89 (.node 59 (.node 29 (.leaf 14) (.leaf 29)) (.node 74 (.leaf 59) (.leaf 74))) (.node 119 (.node 104 (.leaf 89) (.leaf 104)) (.node 134 (.leaf 119) (.node 149 (.leaf 134) (.leaf 149))))
private def t30 : Tree := .node 56 (.leaf 43) (.leaf 56)
private def t32 : Tree := .node 76 (.node 43 (.node 26 (.node 14 (.node 8 (.leaf 1) (.node 13 (.leaf 8) (.leaf 13))) (.node 16 (.leaf 14) (.node 23 (.leaf 16) (.leaf 23)))) (.node 31 (.node 28 (.leaf 26) (.node 29 (.leaf 28) (.leaf 29))) (.node 38 (.leaf 31) (.node 41 (.leaf 38) (.leaf 41))))) (.node 59 (.node 53 (.node 46 (.leaf 43) (.node 49 (.leaf 46) (.leaf 49))) (.node 56 (.leaf 53) (.node 58 (.leaf 56) (.leaf 58)))) (.node 68 (.node 61 (.leaf 59) (.node 64 (.leaf 61) (.leaf 64))) (.node 73 (.node 71 (.leaf 68) (.leaf 71)) (.node 74 (.leaf 73) (.leaf 74)))))) (.node 119 (.node 101 (.node 89 (.node 83 (.leaf 76) (.node 86 (.leaf 83) (.leaf 86))) (.node 91 (.leaf 89) (.node 98 (.leaf 91) (.leaf 98)))) (.node 106 (.node 103 (.leaf 101) (.node 104 (.leaf 103) (.leaf 104))) (.node 116 (.node 113 (.leaf 106) (.leaf 113)) (.node 118 (.leaf 116) (.leaf 118))))) (.node 146 (.node 133 (.node 128 (.leaf 119) (.node 131 (.leaf 128) (.leaf 131))) (.node 134 (.leaf 133) (.node 136 (.leaf 134) (.leaf 136)))) (.node 151 (.node 148 (.leaf 146) (.node 149 (.leaf 148) (.leaf 149))) (.node 161 (.node 158 (.leaf 151) (.leaf 158)) (.node 163 (.leaf 161) (.leaf 163))))))
private def t34 : Tree := .node 79 (.node 43 (.node 26 (.leaf 13) (.node 28 (.leaf 26) (.leaf 28))) (.node 53 (.leaf 43) (.node 58 (.leaf 53) (.leaf 58)))) (.node 116 (.node 98 (.leaf 79) (.node 103 (.leaf 98) (.leaf 103))) (.node 131 (.leaf 116) (.node 133 (.leaf 131) (.leaf 133))))
private def t35 : Tree := .node 59 (.node 26 (.leaf 14) (.node 29 (.leaf 26) (.leaf 29))) (.node 89 (.node 74 (.leaf 59) (.leaf 74)) (.node 119 (.leaf 89) (.leaf 119)))
private def t36 : Tree := .node 79 (.node 41 (.node 19 (.node 4 (.leaf 1) (.node 14 (.leaf 4) (.leaf 14))) (.node 31 (.node 29 (.leaf 19) (.leaf 29)) (.node 34 (.leaf 31) (.leaf 34)))) (.node 61 (.node 46 (.leaf 41) (.node 59 (.leaf 46) (.leaf 59))) (.node 74 (.node 64 (.leaf 61) (.leaf 64)) (.node 76 (.leaf 74) (.leaf 76))))) (.node 124 (.node 94 (.node 89 (.leaf 79) (.node 91 (.leaf 89) (.leaf 91))) (.node 109 (.node 104 (.leaf 94) (.leaf 104)) (.node 119 (.leaf 109) (.leaf 119)))) (.node 139 (.node 134 (.leaf 124) (.node 136 (.leaf 134) (.leaf 136))) (.node 151 (.node 149 (.leaf 139) (.leaf 149)) (.node 164 (.leaf 151) (.leaf 164)))))
private def t37 : Tree := .node 86 (.node 41 (.node 26 (.node 23 (.leaf 8) (.leaf 23)) (.node 38 (.leaf 26) (.leaf 38))) (.node 56 (.node 53 (.leaf 41) (.leaf 53)) (.node 68 (.leaf 56) (.node 83 (.leaf 68) (.leaf 83))))) (.node 128 (.node 101 (.node 98 (.leaf 86) (.leaf 98)) (.node 113 (.leaf 101) (.node 116 (.leaf 113) (.leaf 116)))) (.node 146 (.node 131 (.leaf 128) (.leaf 131)) (.node 158 (.leaf 146) (.node 161 (.leaf 158) (.leaf 161)))))
private def t38 : Tree := .node 89 (.leaf 14) (.node 161 (.leaf 89) (.leaf 161))
private def t40 : Tree := .node 74 (.node 34 (.node 19 (.node 14 (.leaf 1) (.node 16 (.leaf 14) (.leaf 16))) (.node 26 (.leaf 19) (.node 29 (.leaf 26) (.leaf 29)))) (.node 53 (.node 38 (.leaf 34) (.node 49 (.leaf 38) (.leaf 49))) (.node 59 (.leaf 53) (.node 64 (.leaf 59) (.leaf 64))))) (.node 109 (.node 94 (.node 79 (.leaf 74) (.node 89 (.leaf 79) (.leaf 89))) (.node 101 (.leaf 94) (.node 104 (.leaf 101) (.leaf 104)))) (.node 134 (.node 119 (.leaf 109) (.node 124 (.leaf 119) (.leaf 124))) (.node 139 (.leaf 134) (.node 149 (.leaf 139) (.leaf 149)))))
private def t42 : Tree := .node 139 (.leaf 89) (.node 151 (.leaf 139) (.leaf 151))
private def t43 : Tree := .leaf 101
private def t44 : Tree := .node 73 (.node 43 (.node 28 (.leaf 13) (.leaf 28)) (.node 58 (.leaf 43) (.node 71 (.leaf 58) (.leaf 71)))) (.node 118 (.node 103 (.leaf 73) (.leaf 103)) (.node 133 (.leaf 118) (.node 148 (.leaf 133) (.leaf 148))))
private def t45 : Tree := .node 89 (.node 59 (.node 29 (.leaf 14) (.leaf 29)) (.node 74 (.leaf 59) (.leaf 74))) (.node 119 (.node 104 (.leaf 89) (.leaf 104)) (.node 134 (.leaf 119) (.node 149 (.leaf 134) (.leaf 149))))
private def t46 : Tree := .node 161 (.leaf 118) (.leaf 161)
private def t48 : Tree := .node 83 (.node 43 (.node 26 (.node 13 (.leaf 8) (.node 23 (.leaf 13) (.leaf 23))) (.node 38 (.node 28 (.leaf 26) (.leaf 28)) (.node 41 (.leaf 38) (.leaf 41)))) (.node 61 (.node 56 (.node 53 (.leaf 43) (.leaf 53)) (.node 58 (.leaf 56) (.leaf 58))) (.node 71 (.node 68 (.leaf 61) (.leaf 68)) (.node 73 (.leaf 71) (.leaf 73))))) (.node 124 (.node 103 (.node 98 (.node 86 (.leaf 83) (.leaf 86)) (.node 101 (.leaf 98) (.leaf 101))) (.node 116 (.node 113 (.leaf 103) (.leaf 113)) (.node 118 (.leaf 116) (.leaf 118)))) (.node 146 (.node 131 (.node 128 (.leaf 124) (.leaf 128)) (.node 133 (.leaf 131) (.leaf 133))) (.node 158 (.node 148 (.leaf 146) (.leaf 148)) (.node 161 (.leaf 158) (.leaf 161)))))
private def t49 : Tree := .node 89 (.node 41 (.node 29 (.leaf 14) (.leaf 29)) (.node 59 (.leaf 41) (.node 74 (.leaf 59) (.leaf 74)))) (.node 119 (.node 104 (.leaf 89) (.leaf 104)) (.node 134 (.leaf 119) (.node 149 (.leaf 134) (.leaf 149))))
private def t50 : Tree := .node 101 (.leaf 28) (.leaf 101)
private def t52 : Tree := .node 89 (.node 41 (.node 29 (.leaf 14) (.leaf 29)) (.node 59 (.leaf 41) (.node 74 (.leaf 59) (.leaf 74)))) (.node 119 (.node 104 (.leaf 89) (.leaf 104)) (.node 134 (.leaf 119) (.node 149 (.leaf 134) (.leaf 149))))
private def t56 : Tree := .node 89 (.node 49 (.node 29 (.leaf 14) (.leaf 29)) (.node 59 (.leaf 49) (.node 74 (.leaf 59) (.leaf 74)))) (.node 119 (.node 104 (.leaf 89) (.node 106 (.leaf 104) (.leaf 106))) (.node 134 (.leaf 119) (.node 149 (.leaf 134) (.leaf 149))))
private def t57 : Tree := .leaf 71
private def t58 : Tree := .leaf 4
private def t60 : Tree := .node 148 (.leaf 71) (.leaf 148)
private def t62 : Tree := .leaf 163
private def t63 : Tree := .leaf 164
private def treeFn : ℕ → Tree
  | 1 => t1
  | 2 => t2
  | 4 => t4
  | 6 => t6
  | 7 => t7
  | 8 => t8
  | 9 => t9
  | 10 => t10
  | 12 => t12
  | 14 => t14
  | 15 => t15
  | 16 => t16
  | 18 => t18
  | 19 => t19
  | 20 => t20
  | 21 => t21
  | 22 => t22
  | 24 => t24
  | 26 => t26
  | 28 => t28
  | 29 => t29
  | 30 => t30
  | 32 => t32
  | 34 => t34
  | 35 => t35
  | 36 => t36
  | 37 => t37
  | 38 => t38
  | 40 => t40
  | 42 => t42
  | 43 => t43
  | 44 => t44
  | 45 => t45
  | 46 => t46
  | 48 => t48
  | 49 => t49
  | 50 => t50
  | 52 => t52
  | 56 => t56
  | 57 => t57
  | 58 => t58
  | 60 => t60
  | 62 => t62
  | 63 => t63
  | _ => .nil
private theorem hinit : (treeFn 63).mem 164 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c1 : closedMask 165 liveFn spFn treeFn 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c2 : closedMask 165 liveFn spFn treeFn 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c4 : closedMask 165 liveFn spFn treeFn 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c6 : closedMask 165 liveFn spFn treeFn 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c7 : closedMask 165 liveFn spFn treeFn 7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c8 : closedMask 165 liveFn spFn treeFn 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c9 : closedMask 165 liveFn spFn treeFn 9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c10 : closedMask 165 liveFn spFn treeFn 10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c12 : closedMask 165 liveFn spFn treeFn 12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c14 : closedMask 165 liveFn spFn treeFn 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c15 : closedMask 165 liveFn spFn treeFn 15 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c16 : closedMask 165 liveFn spFn treeFn 16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c18 : closedMask 165 liveFn spFn treeFn 18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c19 : closedMask 165 liveFn spFn treeFn 19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c20 : closedMask 165 liveFn spFn treeFn 20 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c21 : closedMask 165 liveFn spFn treeFn 21 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c22 : closedMask 165 liveFn spFn treeFn 22 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c24 : closedMask 165 liveFn spFn treeFn 24 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c26 : closedMask 165 liveFn spFn treeFn 26 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c28 : closedMask 165 liveFn spFn treeFn 28 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c29 : closedMask 165 liveFn spFn treeFn 29 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c30 : closedMask 165 liveFn spFn treeFn 30 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c32 : closedMask 165 liveFn spFn treeFn 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c34 : closedMask 165 liveFn spFn treeFn 34 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c35 : closedMask 165 liveFn spFn treeFn 35 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c36 : closedMask 165 liveFn spFn treeFn 36 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c37 : closedMask 165 liveFn spFn treeFn 37 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c38 : closedMask 165 liveFn spFn treeFn 38 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c40 : closedMask 165 liveFn spFn treeFn 40 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c42 : closedMask 165 liveFn spFn treeFn 42 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c43 : closedMask 165 liveFn spFn treeFn 43 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c44 : closedMask 165 liveFn spFn treeFn 44 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c45 : closedMask 165 liveFn spFn treeFn 45 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c46 : closedMask 165 liveFn spFn treeFn 46 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c48 : closedMask 165 liveFn spFn treeFn 48 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c49 : closedMask 165 liveFn spFn treeFn 49 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c50 : closedMask 165 liveFn spFn treeFn 50 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c52 : closedMask 165 liveFn spFn treeFn 52 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c56 : closedMask 165 liveFn spFn treeFn 56 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c57 : closedMask 165 liveFn spFn treeFn 57 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c58 : closedMask 165 liveFn spFn treeFn 58 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c60 : closedMask 165 liveFn spFn treeFn 60 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c62 : closedMask 165 liveFn spFn treeFn 62 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c63 : closedMask 165 liveFn spFn treeFn 63 = true := by decide +kernel
private theorem hclosed : ∀ m, 1 ≤ m → m < 64 → closedMask 165 liveFn spFn treeFn m = true := by
  intro m hm1 hm64
  interval_cases m
  · exact c1
  · exact c2
  · rfl
  · exact c4
  · rfl
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · rfl
  · exact c12
  · rfl
  · exact c14
  · exact c15
  · exact c16
  · rfl
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · rfl
  · exact c24
  · rfl
  · exact c26
  · rfl
  · exact c28
  · exact c29
  · exact c30
  · rfl
  · exact c32
  · rfl
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · rfl
  · exact c40
  · rfl
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · rfl
  · exact c48
  · exact c49
  · exact c50
  · rfl
  · exact c52
  · rfl
  · rfl
  · rfl
  · exact c56
  · exact c57
  · exact c58
  · rfl
  · exact c60
  · rfl
  · exact c62
  · exact c63
private theorem hbase : ∀ x, x % 3 = 2 → x % 5 = 4 → x % 11 = 10 → x % 13 = 12 → x % 19 = 18 → x % 165 = 164 := by
  intro x h3 h5 h11 _ _
  have d3 : 3 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h3
  have d5 : 5 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h5
  have d11 : 11 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h11
  have d15 : 15 ∣ x + 1 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd d3 d5
  have d165 : 165 ∣ x + 1 := (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd d15 d11
  exact mod_eq_pred_of_dvd_succ (by decide) d165
theorem solve {n : ℕ} (hs : Squarefree n) (hcard : n.primeFactors.card = 265) : OeisA245211.a n ≠ n :=
  walk_impossible (by decide) ps rfl hprod hcert 165 (by decide) (by decide) (by decide)
    liveFn (by intro x ⟨h3, h5, h11, h13, h19⟩; simp only [liveFn, Bool.and_eq_true, decide_eq_true_eq]; rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 165)]; rw [Nat.mod_mod_of_dvd x (by decide : 5 ∣ 165)]; rw [Nat.mod_mod_of_dvd x (by decide : 11 ∣ 165)]; simp_all)
    spFn hsp treeFn hinit hbase hclosed hs hcard
end Case265

namespace Case335
private def ps : List ℕ := [3, 11, 93131, 7327657, 6713103182899, 462968972850605487726216422914611666280373111850525667327093865346827818121]
private theorem hprod : ps.prod = 2 ^ 335 + 1 := by decide +kernel
private theorem hcert : ∀ p ∈ ps, Nat.Prime p := certified (by decide +kernel)
private def liveFn (x : ℕ) : Bool := decide (x % 3 ≠ 0) && decide (x % 5 ≠ 0) && decide (x % 11 ≠ 0) && decide (x % 13 ≠ 0)
private def spFn : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 11
  | 3 => 33
  | 4 => 896
  | 5 => 543
  | 6 => 1276
  | 7 => 1683
  | 8 => 337
  | 9 => 1011
  | 10 => 1562
  | 11 => 396
  | 12 => 1652
  | 13 => 666
  | 14 => 1012
  | 15 => 891
  | 16 => 1114
  | 17 => 1197
  | 18 => 1529
  | 19 => 297
  | 20 => 719
  | 21 => 12
  | 22 => 1474
  | 23 => 132
  | 24 => 43
  | 25 => 129
  | 26 => 473
  | 27 => 1419
  | 28 => 2063
  | 29 => 1899
  | 30 => 1243
  | 31 => 1584
  | 32 => 1751
  | 33 => 963
  | 34 => 2101
  | 35 => 2013
  | 36 => 901
  | 37 => 558
  | 38 => 1331
  | 39 => 1848
  | 40 => 212
  | 41 => 636
  | 42 => 187
  | 43 => 561
  | 44 => 1192
  | 45 => 1431
  | 46 => 242
  | 47 => 726
  | 48 => 809
  | 49 => 282
  | 50 => 319
  | 51 => 957
  | 52 => 1999
  | 53 => 1707
  | 54 => 539
  | 55 => 1617
  | 56 => 218
  | 57 => 654
  | 58 => 253
  | 59 => 759
  | 60 => 133
  | 61 => 399
  | 62 => 1463
  | 63 => 99
  | _ => 1
private theorem hsp : ∀ m < 64, spFn m = subProd ps 2145 m := by decide +kernel
private def t2 : Tree := .node 1021 (.node 673 (.node 449 (.node 224 (.leaf 23) (.leaf 224)) (.node 596 (.leaf 449) (.leaf 596))) (.node 716 (.node 703 (.leaf 673) (.leaf 703)) (.node 746 (.leaf 716) (.node 899 (.leaf 746) (.leaf 899))))) (.node 1361 (.node 1286 (.node 1184 (.leaf 1021) (.leaf 1184)) (.node 1328 (.leaf 1286) (.node 1346 (.leaf 1328) (.leaf 1346)))) (.node 1736 (.node 1454 (.leaf 1361) (.leaf 1454)) (.node 1799 (.leaf 1736) (.node 2044 (.leaf 1799) (.leaf 2044)))))
private def t3 : Tree := .node 2078 (.node 1184 (.leaf 224) (.leaf 1184)) (.node 2111 (.leaf 2078) (.leaf 2111))
private def t4 : Tree := .node 694 (.node 296 (.node 146 (.node 59 (.node 29 (.leaf 14) (.node 41 (.leaf 29) (.leaf 41))) (.node 101 (.leaf 59) (.node 119 (.leaf 101) (.leaf 119)))) (.node 239 (.node 211 (.leaf 146) (.node 224 (.leaf 211) (.leaf 224))) (.node 251 (.leaf 239) (.node 293 (.leaf 251) (.leaf 293))))) (.node 443 (.node 371 (.node 298 (.leaf 296) (.node 349 (.leaf 298) (.leaf 349))) (.node 424 (.leaf 371) (.node 433 (.leaf 424) (.leaf 433)))) (.node 554 (.node 449 (.leaf 443) (.node 479 (.leaf 449) (.leaf 479))) (.node 593 (.leaf 554) (.node 674 (.leaf 593) (.leaf 674)))))) (.node 1288 (.node 976 (.node 901 (.node 764 (.leaf 694) (.node 899 (.leaf 764) (.leaf 899))) (.node 956 (.leaf 901) (.node 971 (.leaf 956) (.leaf 971)))) (.node 1184 (.node 1028 (.leaf 976) (.node 1123 (.leaf 1028) (.leaf 1123))) (.node 1198 (.leaf 1184) (.node 1246 (.leaf 1198) (.leaf 1246))))) (.node 1673 (.node 1409 (.node 1349 (.leaf 1288) (.node 1363 (.leaf 1349) (.leaf 1363))) (.node 1454 (.leaf 1409) (.node 1466 (.leaf 1454) (.leaf 1466)))) (.node 1948 (.node 1753 (.leaf 1673) (.node 1799 (.leaf 1753) (.leaf 1799))) (.node 2081 (.node 1954 (.leaf 1948) (.leaf 1954)) (.node 2111 (.leaf 2081) (.leaf 2111))))))
private def t5 : Tree := .node 1169 (.node 488 (.node 194 (.leaf 116) (.node 233 (.leaf 194) (.leaf 233))) (.node 914 (.node 584 (.leaf 488) (.leaf 584)) (.node 998 (.leaf 914) (.leaf 998)))) (.node 1574 (.node 1316 (.node 1178 (.leaf 1169) (.leaf 1178)) (.node 1571 (.leaf 1316) (.leaf 1571))) (.node 2018 (.node 1829 (.leaf 1574) (.leaf 1829)) (.node 2081 (.leaf 2018) (.leaf 2081))))
private def t6 : Tree := .node 1499 (.node 749 (.node 623 (.leaf 311) (.leaf 623)) (.node 854 (.leaf 749) (.leaf 854))) (.node 1841 (.node 1538 (.leaf 1499) (.leaf 1538)) (.node 1928 (.leaf 1841) (.node 2036 (.leaf 1928) (.leaf 2036))))
private def t8 : Tree := .node 1334 (.node 746 (.node 434 (.node 194 (.node 89 (.node 61 (.leaf 41) (.leaf 61)) (.node 179 (.leaf 89) (.leaf 179))) (.node 359 (.node 284 (.leaf 194) (.leaf 284)) (.node 419 (.leaf 359) (.leaf 419)))) (.node 569 (.node 496 (.node 488 (.leaf 434) (.leaf 488)) (.node 524 (.leaf 496) (.leaf 524))) (.node 644 (.node 584 (.leaf 569) (.leaf 584)) (.node 719 (.leaf 644) (.leaf 719))))) (.node 1013 (.node 944 (.node 839 (.node 824 (.leaf 746) (.leaf 824)) (.node 881 (.leaf 839) (.leaf 881))) (.node 989 (.node 986 (.leaf 944) (.leaf 986)) (.node 1004 (.leaf 989) (.leaf 1004)))) (.node 1201 (.node 1139 (.node 1064 (.leaf 1013) (.leaf 1064)) (.node 1169 (.leaf 1139) (.leaf 1169))) (.node 1244 (.node 1214 (.leaf 1201) (.leaf 1214)) (.node 1289 (.leaf 1244) (.node 1316 (.leaf 1289) (.leaf 1316))))))) (.node 1763 (.node 1556 (.node 1484 (.node 1351 (.node 1336 (.leaf 1334) (.leaf 1336)) (.node 1394 (.leaf 1351) (.leaf 1394))) (.node 1538 (.node 1493 (.leaf 1484) (.leaf 1493)) (.node 1544 (.leaf 1538) (.leaf 1544)))) (.node 1636 (.node 1574 (.node 1568 (.leaf 1556) (.leaf 1568)) (.node 1604 (.leaf 1574) (.leaf 1604))) (.node 1679 (.node 1649 (.leaf 1636) (.leaf 1649)) (.node 1681 (.leaf 1679) (.node 1739 (.leaf 1681) (.leaf 1739)))))) (.node 1886 (.node 1841 (.node 1786 (.node 1769 (.leaf 1763) (.leaf 1769)) (.node 1814 (.leaf 1786) (.leaf 1814))) (.node 1856 (.node 1844 (.leaf 1841) (.leaf 1844)) (.node 1874 (.leaf 1856) (.leaf 1874)))) (.node 1994 (.node 1973 (.node 1889 (.leaf 1886) (.leaf 1889)) (.node 1979 (.leaf 1973) (.leaf 1979))) (.node 2069 (.node 2009 (.leaf 1994) (.leaf 2009)) (.node 2114 (.leaf 2069) (.node 2129 (.leaf 2114) (.leaf 2129)))))))
private def t10 : Tree := .node 443 (.node 59 (.node 29 (.leaf 14) (.leaf 29)) (.node 119 (.leaf 59) (.node 239 (.leaf 119) (.leaf 239)))) (.node 1291 (.node 479 (.leaf 443) (.leaf 479)) (.node 1538 (.leaf 1291) (.node 1841 (.leaf 1538) (.leaf 1841))))
private def t12 : Tree := .node 1109 (.node 674 (.node 509 (.leaf 254) (.node 554 (.leaf 509) (.leaf 554))) (.node 761 (.leaf 674) (.node 1019 (.leaf 761) (.leaf 1019)))) (.node 1523 (.node 1349 (.leaf 1109) (.node 1409 (.leaf 1349) (.leaf 1409))) (.node 1576 (.node 1561 (.leaf 1523) (.leaf 1561)) (.node 1666 (.leaf 1576) (.leaf 1666))))
private def t14 : Tree := .node 389 (.node 194 (.leaf 131) (.node 263 (.leaf 194) (.leaf 263))) (.node 931 (.node 584 (.leaf 389) (.leaf 584)) (.node 1169 (.leaf 931) (.leaf 1169)))
private def t16 : Tree := .node 1013 (.node 563 (.node 346 (.node 226 (.node 158 (.leaf 101) (.node 199 (.leaf 158) (.leaf 199))) (.node 281 (.node 254 (.leaf 226) (.leaf 254)) (.node 326 (.leaf 281) (.leaf 326)))) (.node 428 (.node 404 (.node 349 (.leaf 346) (.leaf 349)) (.node 419 (.leaf 404) (.leaf 419))) (.node 469 (.node 464 (.leaf 428) (.leaf 464)) (.node 509 (.leaf 469) (.leaf 509))))) (.node 701 (.node 653 (.node 571 (.node 566 (.leaf 563) (.leaf 566)) (.node 608 (.leaf 571) (.leaf 608))) (.node 674 (.node 661 (.leaf 653) (.leaf 661)) (.node 698 (.leaf 674) (.leaf 698)))) (.node 809 (.node 724 (.node 709 (.leaf 701) (.leaf 709)) (.node 766 (.leaf 724) (.leaf 766))) (.node 881 (.node 839 (.leaf 809) (.leaf 839)) (.node 989 (.leaf 881) (.leaf 989)))))) (.node 1471 (.node 1286 (.node 1151 (.node 1019 (.leaf 1013) (.node 1036 (.leaf 1019) (.leaf 1036))) (.node 1214 (.node 1186 (.leaf 1151) (.leaf 1186)) (.node 1279 (.leaf 1214) (.leaf 1279)))) (.node 1403 (.node 1304 (.node 1291 (.leaf 1286) (.leaf 1291)) (.node 1376 (.leaf 1304) (.leaf 1376))) (.node 1421 (.node 1409 (.leaf 1403) (.leaf 1409)) (.node 1424 (.leaf 1421) (.leaf 1424))))) (.node 1784 (.node 1679 (.node 1619 (.node 1484 (.leaf 1471) (.leaf 1484)) (.node 1624 (.leaf 1619) (.leaf 1624))) (.node 1739 (.node 1724 (.leaf 1679) (.leaf 1724)) (.node 1763 (.leaf 1739) (.leaf 1763)))) (.node 1964 (.node 1876 (.node 1814 (.leaf 1784) (.leaf 1814)) (.node 1934 (.leaf 1876) (.leaf 1934))) (.node 2039 (.node 1979 (.leaf 1964) (.leaf 1979)) (.node 2089 (.leaf 2039) (.leaf 2089))))))
private def t18 : Tree := .node 1409 (.node 1349 (.leaf 674) (.leaf 1349)) (.node 1429 (.leaf 1409) (.node 1786 (.leaf 1429) (.leaf 1786)))
private def t19 : Tree := .leaf 476
private def t20 : Tree := .node 1159 (.node 679 (.node 623 (.leaf 311) (.leaf 623)) (.node 931 (.leaf 679) (.node 1031 (.leaf 931) (.leaf 1031)))) (.node 1519 (.node 1399 (.leaf 1159) (.node 1411 (.leaf 1399) (.leaf 1411))) (.node 1864 (.leaf 1519) (.node 2063 (.leaf 1864) (.leaf 2063))))
private def t21 : Tree := .node 1181 (.node 941 (.leaf 386) (.leaf 941)) (.node 2051 (.leaf 1181) (.leaf 2051))
private def t22 : Tree := .leaf 1418
private def t24 : Tree := .node 1301 (.node 551 (.node 281 (.node 148 (.leaf 133) (.leaf 148)) (.node 386 (.leaf 281) (.leaf 386))) (.node 853 (.node 701 (.leaf 551) (.leaf 701)) (.node 898 (.leaf 853) (.leaf 898)))) (.node 1978 (.node 1811 (.node 1363 (.leaf 1301) (.leaf 1363)) (.node 1886 (.leaf 1811) (.leaf 1886))) (.node 2081 (.node 2066 (.leaf 1978) (.leaf 2066)) (.node 2083 (.leaf 2081) (.leaf 2083))))
private def t26 : Tree := .leaf 1031
private def t28 : Tree := .node 568 (.node 283 (.leaf 131) (.node 566 (.leaf 283) (.leaf 566))) (.node 1213 (.node 1138 (.leaf 568) (.leaf 1138)) (.node 1678 (.leaf 1213) (.leaf 1678)))
private def t29 : Tree := .node 1094 (.node 809 (.leaf 404) (.leaf 809)) (.node 1619 (.leaf 1094) (.leaf 1619))
private def t30 : Tree := .node 1663 (.leaf 1466) (.leaf 1663)
private def t32 : Tree := .node 1388 (.node 809 (.node 433 (.node 263 (.node 139 (.leaf 131) (.node 158 (.leaf 139) (.leaf 158))) (.node 404 (.leaf 263) (.node 406 (.leaf 404) (.leaf 406)))) (.node 589 (.node 523 (.leaf 433) (.node 536 (.leaf 523) (.leaf 536))) (.node 683 (.node 628 (.leaf 589) (.leaf 628)) (.node 763 (.leaf 683) (.leaf 763))))) (.node 1151 (.node 1048 (.node 868 (.leaf 809) (.node 1004 (.leaf 868) (.leaf 1004))) (.node 1094 (.node 1064 (.leaf 1048) (.leaf 1064)) (.node 1141 (.leaf 1094) (.leaf 1141)))) (.node 1288 (.node 1256 (.leaf 1151) (.node 1279 (.leaf 1256) (.leaf 1279))) (.node 1363 (.node 1333 (.leaf 1288) (.leaf 1333)) (.node 1366 (.leaf 1363) (.leaf 1366)))))) (.node 1766 (.node 1588 (.node 1519 (.node 1409 (.leaf 1388) (.node 1453 (.leaf 1409) (.leaf 1453))) (.node 1528 (.leaf 1519) (.node 1574 (.leaf 1528) (.leaf 1574)))) (.node 1616 (.node 1598 (.leaf 1588) (.node 1604 (.leaf 1598) (.leaf 1604))) (.node 1711 (.node 1619 (.leaf 1616) (.leaf 1619)) (.node 1753 (.leaf 1711) (.leaf 1753))))) (.node 1961 (.node 1871 (.node 1769 (.leaf 1766) (.node 1796 (.leaf 1769) (.leaf 1796))) (.node 1946 (.node 1874 (.leaf 1871) (.leaf 1874)) (.node 1948 (.leaf 1946) (.leaf 1948)))) (.node 2053 (.node 1999 (.leaf 1961) (.node 2009 (.leaf 1999) (.leaf 2009))) (.node 2098 (.node 2071 (.leaf 2053) (.leaf 2071)) (.node 2129 (.leaf 2098) (.leaf 2129))))))
private def t33 : Tree := .node 1523 (.node 1004 (.node 761 (.node 509 (.leaf 254) (.node 584 (.leaf 509) (.leaf 584))) (.node 911 (.leaf 761) (.node 986 (.leaf 911) (.leaf 986)))) (.node 1064 (.node 1013 (.leaf 1004) (.node 1019 (.leaf 1013) (.leaf 1019))) (.node 1169 (.leaf 1064) (.node 1244 (.leaf 1169) (.leaf 1244))))) (.node 1874 (.node 1604 (.node 1568 (.leaf 1523) (.node 1574 (.leaf 1568) (.leaf 1574))) (.node 1823 (.leaf 1604) (.node 1856 (.leaf 1823) (.leaf 1856)))) (.node 2048 (.node 1973 (.leaf 1874) (.node 2009 (.leaf 1973) (.leaf 2009))) (.node 2114 (.node 2096 (.leaf 2048) (.leaf 2096)) (.node 2129 (.leaf 2114) (.leaf 2129)))))
private def t34 : Tree := .node 1484 (.node 989 (.leaf 824) (.node 1154 (.leaf 989) (.leaf 1154))) (.node 1814 (.node 1649 (.leaf 1484) (.leaf 1649)) (.node 1979 (.leaf 1814) (.leaf 1979)))
private def t36 : Tree := .node 899 (.node 449 (.node 224 (.leaf 23) (.node 431 (.leaf 224) (.leaf 431))) (.node 599 (.node 596 (.leaf 449) (.leaf 596)) (.node 863 (.leaf 599) (.leaf 863)))) (.node 1286 (.node 938 (.leaf 899) (.node 1184 (.leaf 938) (.leaf 1184))) (.node 1541 (.node 1361 (.leaf 1286) (.leaf 1361)) (.node 1799 (.leaf 1541) (.leaf 1799))))
private def t40 : Tree := .node 854 (.node 419 (.node 323 (.leaf 161) (.node 406 (.leaf 323) (.leaf 406))) (.node 596 (.leaf 419) (.node 749 (.leaf 596) (.leaf 749)))) (.node 1193 (.node 976 (.leaf 854) (.node 1006 (.leaf 976) (.leaf 1006))) (.node 1411 (.leaf 1193) (.node 1499 (.leaf 1411) (.leaf 1499))))
private def t42 : Tree := .leaf 353
private def t44 : Tree := .node 1688 (.node 29 (.leaf 14) (.leaf 29)) (.node 1916 (.leaf 1688) (.node 1996 (.leaf 1916) (.leaf 1996)))
private def t46 : Tree := .leaf 1546
private def t48 : Tree := .node 826 (.node 119 (.node 34 (.node 29 (.leaf 14) (.leaf 29)) (.node 59 (.leaf 34) (.node 89 (.leaf 59) (.leaf 89)))) (.node 413 (.node 206 (.leaf 119) (.node 239 (.leaf 206) (.leaf 239))) (.node 479 (.leaf 413) (.node 574 (.leaf 479) (.leaf 574))))) (.node 1699 (.node 1541 (.node 938 (.leaf 826) (.node 959 (.leaf 938) (.leaf 959))) (.node 1654 (.leaf 1541) (.node 1669 (.leaf 1654) (.leaf 1669)))) (.node 1919 (.node 1906 (.leaf 1699) (.node 1909 (.leaf 1906) (.leaf 1909))) (.node 1921 (.leaf 1919) (.node 2026 (.leaf 1921) (.leaf 2026)))))
private def t49 : Tree := .node 566 (.node 551 (.leaf 191) (.leaf 551)) (.node 1271 (.leaf 566) (.node 2066 (.leaf 1271) (.leaf 2066)))
private def t50 : Tree := .leaf 739
private def t52 : Tree := .node 743 (.leaf 371) (.node 874 (.leaf 743) (.leaf 874))
private def t56 : Tree := .node 1723 (.node 1303 (.node 1018 (.leaf 508) (.leaf 1018)) (.node 1721 (.leaf 1303) (.leaf 1721))) (.node 2036 (.node 1933 (.leaf 1723) (.leaf 1933)) (.node 2038 (.leaf 2036) (.leaf 2038)))
private def t57 : Tree := .node 1289 (.node 644 (.leaf 434) (.leaf 644)) (.node 1394 (.leaf 1289) (.node 1769 (.leaf 1394) (.leaf 1769)))
private def t58 : Tree := .leaf 1873
private def t60 : Tree := .node 2128 (.leaf 1061) (.leaf 2128)
private def t62 : Tree := .leaf 2143
private def t63 : Tree := .leaf 2144
private def treeFn : ℕ → Tree
  | 2 => t2
  | 3 => t3
  | 4 => t4
  | 5 => t5
  | 6 => t6
  | 8 => t8
  | 10 => t10
  | 12 => t12
  | 14 => t14
  | 16 => t16
  | 18 => t18
  | 19 => t19
  | 20 => t20
  | 21 => t21
  | 22 => t22
  | 24 => t24
  | 26 => t26
  | 28 => t28
  | 29 => t29
  | 30 => t30
  | 32 => t32
  | 33 => t33
  | 34 => t34
  | 36 => t36
  | 40 => t40
  | 42 => t42
  | 44 => t44
  | 46 => t46
  | 48 => t48
  | 49 => t49
  | 50 => t50
  | 52 => t52
  | 56 => t56
  | 57 => t57
  | 58 => t58
  | 60 => t60
  | 62 => t62
  | 63 => t63
  | _ => .nil
private theorem hinit : (treeFn 63).mem 2144 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c2 : closedMask 2145 liveFn spFn treeFn 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c3 : closedMask 2145 liveFn spFn treeFn 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c4 : closedMask 2145 liveFn spFn treeFn 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c5 : closedMask 2145 liveFn spFn treeFn 5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c6 : closedMask 2145 liveFn spFn treeFn 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c8 : closedMask 2145 liveFn spFn treeFn 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c10 : closedMask 2145 liveFn spFn treeFn 10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c12 : closedMask 2145 liveFn spFn treeFn 12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c14 : closedMask 2145 liveFn spFn treeFn 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c16 : closedMask 2145 liveFn spFn treeFn 16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c18 : closedMask 2145 liveFn spFn treeFn 18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c19 : closedMask 2145 liveFn spFn treeFn 19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c20 : closedMask 2145 liveFn spFn treeFn 20 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c21 : closedMask 2145 liveFn spFn treeFn 21 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c22 : closedMask 2145 liveFn spFn treeFn 22 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c24 : closedMask 2145 liveFn spFn treeFn 24 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c26 : closedMask 2145 liveFn spFn treeFn 26 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c28 : closedMask 2145 liveFn spFn treeFn 28 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c29 : closedMask 2145 liveFn spFn treeFn 29 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c30 : closedMask 2145 liveFn spFn treeFn 30 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c32 : closedMask 2145 liveFn spFn treeFn 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c33 : closedMask 2145 liveFn spFn treeFn 33 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c34 : closedMask 2145 liveFn spFn treeFn 34 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c36 : closedMask 2145 liveFn spFn treeFn 36 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c40 : closedMask 2145 liveFn spFn treeFn 40 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c42 : closedMask 2145 liveFn spFn treeFn 42 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c44 : closedMask 2145 liveFn spFn treeFn 44 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c46 : closedMask 2145 liveFn spFn treeFn 46 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c48 : closedMask 2145 liveFn spFn treeFn 48 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c49 : closedMask 2145 liveFn spFn treeFn 49 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c50 : closedMask 2145 liveFn spFn treeFn 50 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c52 : closedMask 2145 liveFn spFn treeFn 52 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c56 : closedMask 2145 liveFn spFn treeFn 56 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c57 : closedMask 2145 liveFn spFn treeFn 57 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c58 : closedMask 2145 liveFn spFn treeFn 58 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c60 : closedMask 2145 liveFn spFn treeFn 60 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c62 : closedMask 2145 liveFn spFn treeFn 62 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c63 : closedMask 2145 liveFn spFn treeFn 63 = true := by decide +kernel
private theorem hclosed : ∀ m, 1 ≤ m → m < 64 → closedMask 2145 liveFn spFn treeFn m = true := by
  intro m hm1 hm64
  interval_cases m
  · rfl
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · rfl
  · exact c8
  · rfl
  · exact c10
  · rfl
  · exact c12
  · rfl
  · exact c14
  · rfl
  · exact c16
  · rfl
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · rfl
  · exact c24
  · rfl
  · exact c26
  · rfl
  · exact c28
  · exact c29
  · exact c30
  · rfl
  · exact c32
  · exact c33
  · exact c34
  · rfl
  · exact c36
  · rfl
  · rfl
  · rfl
  · exact c40
  · rfl
  · exact c42
  · rfl
  · exact c44
  · rfl
  · exact c46
  · rfl
  · exact c48
  · exact c49
  · exact c50
  · rfl
  · exact c52
  · rfl
  · rfl
  · rfl
  · exact c56
  · exact c57
  · exact c58
  · rfl
  · exact c60
  · rfl
  · exact c62
  · exact c63
private theorem hbase : ∀ x, x % 3 = 2 → x % 5 = 4 → x % 11 = 10 → x % 13 = 12 → x % 19 = 18 → x % 2145 = 2144 := by
  intro x h3 h5 h11 h13 _
  have d3 : 3 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h3
  have d5 : 5 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h5
  have d11 : 11 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h11
  have d13 : 13 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h13
  have d15 : 15 ∣ x + 1 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd d3 d5
  have d165 : 165 ∣ x + 1 := (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd d15 d11
  have d2145 : 2145 ∣ x + 1 := (by decide : Nat.Coprime 165 13).mul_dvd_of_dvd_of_dvd d165 d13
  exact mod_eq_pred_of_dvd_succ (by decide) d2145
theorem solve {n : ℕ} (hs : Squarefree n) (hcard : n.primeFactors.card = 335) : OeisA245211.a n ≠ n :=
  walk_impossible (by decide) ps rfl hprod hcert 2145 (by decide) (by decide) (by decide)
    liveFn (by intro x ⟨h3, h5, h11, h13, h19⟩; simp only [liveFn, Bool.and_eq_true, decide_eq_true_eq]; rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 2145)]; rw [Nat.mod_mod_of_dvd x (by decide : 5 ∣ 2145)]; rw [Nat.mod_mod_of_dvd x (by decide : 11 ∣ 2145)]; rw [Nat.mod_mod_of_dvd x (by decide : 13 ∣ 2145)]; simp_all)
    spFn hsp treeFn hinit hbase hclosed hs hcard
end Case335

namespace Case299
private def ps : List ℕ := [3, 2393, 2731, 2796203, 834490119087067, 22263485343435683412693923533443917032613157943146077977190561]
private theorem hprod : ps.prod = 2 ^ 299 + 1 := by decide +kernel
private theorem hcert : ∀ p ∈ ps, Nat.Prime p := certified (by decide +kernel)
private def liveFn (x : ℕ) : Bool := decide (x % 3 ≠ 0) && decide (x % 5 ≠ 0) && decide (x % 11 ≠ 0) && decide (x % 13 ≠ 0) && decide (x % 19 ≠ 0)
private def spFn : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 2393
  | 3 => 7179
  | 4 => 2731
  | 5 => 8193
  | 6 => 14483
  | 7 => 2694
  | 8 => 24863
  | 9 => 33834
  | 10 => 35614
  | 11 => 25332
  | 12 => 3023
  | 13 => 9069
  | 14 => 20404
  | 15 => 20457
  | 16 => 8737
  | 17 => 26211
  | 18 => 326
  | 19 => 978
  | 20 => 19072
  | 21 => 16461
  | 22 => 34451
  | 23 => 21843
  | 24 => 3881
  | 25 => 11643
  | 26 => 35848
  | 27 => 26034
  | 28 => 2711
  | 29 => 8133
  | 30 => 7378
  | 31 => 22134
  | 32 => 37376
  | 33 => 30618
  | 34 => 24298
  | 35 => 32139
  | 36 => 23336
  | 37 => 29253
  | 38 => 8698
  | 39 => 26094
  | 40 => 24733
  | 41 => 33444
  | 42 => 9809
  | 43 => 29427
  | 44 => 14788
  | 45 => 3609
  | 46 => 12344
  | 47 => 37032
  | 48 => 25052
  | 49 => 34401
  | 50 => 39586
  | 51 => 37248
  | 52 => 30122
  | 53 => 8856
  | 54 => 27106
  | 55 => 40563
  | 56 => 9211
  | 57 => 27633
  | 58 => 34223
  | 59 => 21159
  | 60 => 9406
  | 61 => 28218
  | 62 => 11798
  | 63 => 35394
  | _ => 1
private theorem hsp : ∀ m < 64, spFn m = subProd ps 40755 m := by decide +kernel
private def t2 : Tree := .node 21949 (.node 12401 (.node 6026 (.node 2174 (.node 1393 (.node 964 (.leaf 736) (.node 1091 (.leaf 964) (.leaf 1091))) (.node 1541 (.leaf 1393) (.node 2066 (.leaf 1541) (.leaf 2066)))) (.node 4016 (.node 2378 (.leaf 2174) (.node 2456 (.leaf 2378) (.leaf 2456))) (.node 4349 (.node 4211 (.leaf 4016) (.leaf 4211)) (.node 4406 (.leaf 4349) (.leaf 4406))))) (.node 7829 (.node 6551 (.node 6268 (.leaf 6026) (.node 6356 (.leaf 6268) (.leaf 6356))) (.node 7009 (.leaf 6551) (.node 7526 (.leaf 7009) (.leaf 7526)))) (.node 10033 (.node 8501 (.leaf 7829) (.node 9403 (.leaf 8501) (.leaf 9403))) (.node 10363 (.node 10129 (.leaf 10033) (.leaf 10129)) (.node 10394 (.leaf 10363) (.leaf 10394)))))) (.node 16603 (.node 13514 (.node 12979 (.node 12436 (.leaf 12401) (.node 12596 (.leaf 12436) (.leaf 12596))) (.node 13181 (.leaf 12979) (.node 13298 (.leaf 13181) (.leaf 13298)))) (.node 15659 (.node 13606 (.leaf 13514) (.node 15553 (.leaf 13606) (.leaf 15553))) (.node 15716 (.node 15673 (.leaf 15659) (.leaf 15673)) (.node 16301 (.leaf 15716) (.leaf 16301))))) (.node 20068 (.node 18836 (.node 17471 (.leaf 16603) (.node 18808 (.leaf 17471) (.leaf 18808))) (.node 19226 (.node 19099 (.leaf 18836) (.leaf 19099)) (.node 19421 (.leaf 19226) (.leaf 19421)))) (.node 21464 (.node 21176 (.leaf 20068) (.node 21371 (.leaf 21176) (.leaf 21371))) (.node 21704 (.node 21566 (.leaf 21464) (.leaf 21566)) (.node 21943 (.leaf 21704) (.leaf 21943))))))) (.node 30919 (.node 26434 (.node 24356 (.node 22609 (.node 22463 (.leaf 21949) (.node 22541 (.leaf 22463) (.leaf 22541))) (.node 22736 (.leaf 22609) (.node 23711 (.leaf 22736) (.leaf 23711)))) (.node 25076 (.node 24718 (.leaf 24356) (.node 24874 (.leaf 24718) (.leaf 24874))) (.node 25339 (.node 25078 (.leaf 25076) (.leaf 25078)) (.node 25466 (.leaf 25339) (.leaf 25466))))) (.node 28153 (.node 27134 (.node 26831 (.leaf 26434) (.node 27026 (.leaf 26831) (.leaf 27026))) (.node 27524 (.leaf 27134) (.node 27866 (.leaf 27524) (.leaf 27866)))) (.node 29561 (.node 28213 (.leaf 28153) (.node 29171 (.leaf 28213) (.leaf 29171))) (.node 30529 (.node 30133 (.leaf 29561) (.leaf 30133)) (.node 30731 (.leaf 30529) (.leaf 30731)))))) (.node 35443 (.node 33944 (.node 31351 (.node 31309 (.leaf 30919) (.node 31348 (.leaf 31309) (.leaf 31348))) (.node 31433 (.leaf 31351) (.node 31706 (.leaf 31433) (.leaf 31706)))) (.node 34453 (.node 34046 (.leaf 33944) (.node 34139 (.leaf 34046) (.leaf 34139))) (.node 34543 (.node 34483 (.leaf 34453) (.leaf 34483)) (.node 35021 (.leaf 34543) (.leaf 35021))))) (.node 37751 (.node 35836 (.node 35641 (.leaf 35443) (.node 35833 (.leaf 35641) (.leaf 35833))) (.node 37618 (.node 36031 (.leaf 35836) (.leaf 36031)) (.node 37673 (.leaf 37618) (.leaf 37673)))) (.node 38531 (.node 38293 (.leaf 37751) (.node 38336 (.leaf 38293) (.leaf 38336))) (.node 40481 (.node 40138 (.leaf 38531) (.leaf 40138)) (.node 40676 (.leaf 40481) (.leaf 40676)))))))
private def t3 : Tree := .node 18809 (.node 7316 (.node 3134 (.node 983 (.node 491 (.leaf 464) (.leaf 491)) (.node 2336 (.leaf 983) (.node 2894 (.leaf 2336) (.leaf 2894)))) (.node 6689 (.node 5534 (.leaf 3134) (.node 6269 (.leaf 5534) (.leaf 6269))) (.node 7028 (.leaf 6689) (.node 7154 (.leaf 7028) (.leaf 7154))))) (.node 12764 (.node 10304 (.node 8291 (.leaf 7316) (.node 9404 (.leaf 8291) (.leaf 9404))) (.node 10436 (.leaf 10304) (.node 12539 (.leaf 10436) (.leaf 12539)))) (.node 15674 (.node 13379 (.leaf 12764) (.node 14633 (.leaf 13379) (.leaf 14633))) (.node 16583 (.leaf 15674) (.node 16961 (.leaf 16583) (.leaf 16961)))))) (.node 31208 (.node 25079 (.node 22238 (.node 20609 (.leaf 18809) (.node 22031 (.leaf 20609) (.leaf 22031))) (.node 23891 (.leaf 22238) (.node 23954 (.leaf 23891) (.leaf 23954)))) (.node 26759 (.node 25529 (.leaf 25079) (.node 26594 (.leaf 25529) (.leaf 26594))) (.node 27491 (.leaf 26759) (.node 28214 (.leaf 27491) (.leaf 28214))))) (.node 34484 (.node 33536 (.node 31496 (.leaf 31208) (.node 32354 (.leaf 31496) (.leaf 32354))) (.node 33674 (.leaf 33536) (.node 33938 (.leaf 33674) (.leaf 33938)))) (.node 37214 (.node 34706 (.leaf 34484) (.node 36554 (.leaf 34706) (.leaf 36554))) (.node 37346 (.leaf 37214) (.node 37619 (.leaf 37346) (.leaf 37619))))))
private def t4 : Tree := .node 23828 (.node 12869 (.node 7244 (.node 5788 (.node 1916 (.node 1511 (.leaf 134) (.node 1676 (.leaf 1511) (.leaf 1676))) (.node 5156 (.leaf 1916) (.node 5294 (.leaf 5156) (.leaf 5294)))) (.node 6824 (.node 6434 (.leaf 5788) (.node 6508 (.leaf 6434) (.leaf 6508))) (.node 7019 (.leaf 6824) (.node 7214 (.leaf 7019) (.leaf 7214))))) (.node 8969 (.node 7948 (.node 7721 (.leaf 7244) (.node 7838 (.leaf 7721) (.leaf 7838))) (.node 7994 (.leaf 7948) (.node 8201 (.leaf 7994) (.leaf 8201)))) (.node 11036 (.node 9164 (.leaf 8969) (.node 10828 (.leaf 9164) (.leaf 10828))) (.node 12491 (.node 12271 (.leaf 11036) (.leaf 12271)) (.node 12791 (.leaf 12491) (.leaf 12791)))))) (.node 15784 (.node 14489 (.node 13688 (.node 13454 (.leaf 12869) (.node 13649 (.leaf 13454) (.leaf 13649))) (.node 13844 (.leaf 13688) (.node 14039 (.leaf 13844) (.leaf 14039)))) (.node 15194 (.node 14546 (.leaf 14489) (.node 14681 (.leaf 14546) (.leaf 14681))) (.node 15443 (.node 15404 (.leaf 15194) (.leaf 15404)) (.node 15764 (.leaf 15443) (.leaf 15764))))) (.node 19889 (.node 16916 (.node 15989 (.leaf 15784) (.node 16184 (.leaf 15989) (.leaf 16184))) (.node 17354 (.leaf 16916) (.node 18329 (.leaf 17354) (.leaf 18329)))) (.node 21176 (.node 20318 (.leaf 19889) (.node 20771 (.leaf 20318) (.leaf 20771))) (.node 23594 (.node 23024 (.leaf 21176) (.leaf 23024)) (.node 23789 (.leaf 23594) (.leaf 23789))))))) (.node 31979 (.node 27221 (.node 24476 (.node 24116 (.node 23984 (.leaf 23828) (.node 23999 (.leaf 23984) (.leaf 23999))) (.node 24296 (.leaf 24116) (.node 24374 (.leaf 24296) (.leaf 24374)))) (.node 25154 (.node 24718 (.leaf 24476) (.node 24983 (.leaf 24718) (.leaf 24983))) (.node 25196 (.leaf 25154) (.node 26909 (.leaf 25196) (.leaf 26909))))) (.node 28976 (.node 28079 (.node 27299 (.leaf 27221) (.node 27974 (.leaf 27299) (.leaf 27974))) (.node 28108 (.leaf 28079) (.node 28469 (.leaf 28108) (.leaf 28469)))) (.node 30809 (.node 29054 (.leaf 28976) (.node 29093 (.leaf 29054) (.leaf 29093))) (.node 31529 (.node 31088 (.leaf 30809) (.leaf 31088)) (.node 31628 (.leaf 31529) (.leaf 31628)))))) (.node 36191 (.node 32954 (.node 32369 (.node 32174 (.leaf 31979) (.node 32291 (.leaf 32174) (.leaf 32291))) (.node 32564 (.leaf 32369) (.node 32759 (.leaf 32564) (.leaf 32759)))) (.node 34994 (.node 33833 (.leaf 32954) (.node 34904 (.leaf 33833) (.leaf 34904))) (.node 35921 (.node 35276 (.leaf 34994) (.leaf 35276)) (.node 36038 (.leaf 35921) (.leaf 36038))))) (.node 38396 (.node 36854 (.node 36464 (.leaf 36191) (.node 36659 (.leaf 36464) (.leaf 36659))) (.node 37874 (.leaf 36854) (.node 37946 (.leaf 37874) (.leaf 37946)))) (.node 39326 (.node 38609 (.leaf 38396) (.node 38804 (.leaf 38609) (.leaf 38804))) (.node 39896 (.node 39779 (.leaf 39326) (.leaf 39779)) (.node 40481 (.leaf 39896) (.leaf 40481)))))))
private def t6 : Tree := .node 26938 (.node 9764 (.node 6733 (.node 5381 (.leaf 3626) (.leaf 5381)) (.node 7253 (.leaf 6733) (.leaf 7253))) (.node 18446 (.node 15131 (.leaf 9764) (.leaf 15131)) (.node 19529 (.leaf 18446) (.leaf 19529)))) (.node 34631 (.node 29791 (.node 27416 (.leaf 26938) (.leaf 27416)) (.node 32876 (.leaf 29791) (.leaf 32876))) (.node 35674 (.node 34691 (.leaf 34631) (.leaf 34691)) (.node 39059 (.leaf 35674) (.leaf 39059))))
private def t7 : Tree := .node 33446 (.node 26138 (.leaf 18074) (.leaf 26138)) (.node 36149 (.leaf 33446) (.leaf 36149))
private def t8 : Tree := .node 17789 (.node 10528 (.node 4349 (.node 2338 (.node 1448 (.node 1004 (.leaf 131) (.node 1363 (.leaf 1004) (.leaf 1363))) (.node 2174 (.node 2009 (.leaf 1448) (.leaf 2009)) (.node 2306 (.leaf 2174) (.leaf 2306)))) (.node 4019 (.node 2891 (.leaf 2338) (.node 2923 (.leaf 2891) (.leaf 2923))) (.node 4093 (.node 4061 (.leaf 4019) (.leaf 4061)) (.node 4304 (.leaf 4093) (.leaf 4304))))) (.node 6901 (.node 6026 (.node 4958 (.leaf 4349) (.node 5458 (.leaf 4958) (.leaf 5458))) (.node 6433 (.node 6401 (.leaf 6026) (.leaf 6401)) (.node 6596 (.leaf 6433) (.leaf 6596)))) (.node 8609 (.node 8188 (.node 8039 (.leaf 6901) (.leaf 8039)) (.node 8351 (.leaf 8188) (.leaf 8351))) (.node 9638 (.node 8894 (.leaf 8609) (.leaf 8894)) (.node 10064 (.leaf 9638) (.leaf 10064)))))) (.node 14684 (.node 13496 (.node 11081 (.node 10691 (.leaf 10528) (.node 10918 (.leaf 10691) (.leaf 10918))) (.node 12134 (.node 11113 (.leaf 11081) (.leaf 11113)) (.node 12704 (.leaf 12134) (.leaf 12704)))) (.node 13859 (.node 13631 (.leaf 13496) (.node 13804 (.leaf 13631) (.leaf 13804))) (.node 14389 (.node 14081 (.leaf 13859) (.leaf 14081)) (.node 14666 (.leaf 14389) (.leaf 14666))))) (.node 15871 (.node 15091 (.node 14818 (.leaf 14684) (.node 15013 (.leaf 14818) (.leaf 15013))) (.node 15731 (.node 15286 (.leaf 15091) (.leaf 15286)) (.node 15754 (.leaf 15731) (.leaf 15754)))) (.node 16541 (.node 16394 (.node 16066 (.leaf 15871) (.leaf 16066)) (.node 16421 (.leaf 16394) (.leaf 16421))) (.node 17158 (.node 17041 (.leaf 16541) (.leaf 17041)) (.node 17219 (.leaf 17158) (.leaf 17219))))))) (.node 27281 (.node 21838 (.node 20473 (.node 18176 (.node 17899 (.leaf 17789) (.node 17984 (.leaf 17899) (.leaf 17984))) (.node 19303 (.node 18523 (.leaf 18176) (.leaf 18523)) (.node 19381 (.leaf 19303) (.leaf 19381)))) (.node 21058 (.node 20879 (.leaf 20473) (.node 20948 (.leaf 20879) (.leaf 20948))) (.node 21206 (.node 21101 (.leaf 21058) (.leaf 21101)) (.node 21464 (.leaf 21206) (.leaf 21464))))) (.node 24824 (.node 22856 (.node 22001 (.leaf 21838) (.node 22579 (.leaf 22001) (.leaf 22579))) (.node 24061 (.node 23593 (.leaf 22856) (.leaf 23593)) (.node 24311 (.leaf 24061) (.leaf 24311)))) (.node 25933 (.node 25409 (.node 25196 (.leaf 24824) (.leaf 25196)) (.node 25816 (.leaf 25409) (.leaf 25816))) (.node 26729 (.node 26681 (.leaf 25933) (.leaf 26681)) (.node 26993 (.leaf 26729) (.leaf 26993)))))) (.node 33191 (.node 30028 (.node 28124 (.node 27719 (.leaf 27281) (.node 27883 (.leaf 27719) (.leaf 27883))) (.node 29369 (.node 28796 (.leaf 28124) (.leaf 28796)) (.node 29638 (.leaf 29369) (.leaf 29638)))) (.node 32134 (.node 31666 (.node 30851 (.leaf 30028) (.leaf 30851)) (.node 31946 (.leaf 31666) (.leaf 31946))) (.node 32531 (.node 32173 (.leaf 32134) (.leaf 32173)) (.node 32789 (.leaf 32531) (.leaf 32789))))) (.node 35276 (.node 33889 (.node 33343 (.leaf 33191) (.node 33701 (.leaf 33343) (.leaf 33701))) (.node 34318 (.node 34279 (.leaf 33889) (.leaf 34279)) (.node 34439 (.leaf 34318) (.leaf 34439)))) (.node 36463 (.node 35683 (.node 35371 (.leaf 35276) (.leaf 35371)) (.node 35831 (.leaf 35683) (.leaf 35831))) (.node 37516 (.node 37321 (.leaf 36463) (.leaf 37321)) (.node 40721 (.leaf 37516) (.leaf 40721)))))))
private def t9 : Tree := .node 18836 (.node 7253 (.node 3704 (.node 2729 (.node 2144 (.leaf 974) (.leaf 2144)) (.node 3626 (.leaf 2729) (.leaf 3626))) (.node 6434 (.node 4601 (.leaf 3704) (.leaf 4601)) (.node 6824 (.leaf 6434) (.node 7019 (.leaf 6824) (.leaf 7019))))) (.node 11114 (.node 7838 (.node 7526 (.leaf 7253) (.leaf 7526)) (.node 10724 (.leaf 7838) (.leaf 10724))) (.node 12869 (.node 11426 (.leaf 11114) (.leaf 11426)) (.node 14039 (.leaf 12869) (.node 15404 (.leaf 14039) (.leaf 15404)))))) (.node 25934 (.node 23594 (.node 21449 (.node 20864 (.leaf 18836) (.leaf 20864)) (.node 22229 (.leaf 21449) (.leaf 22229))) (.node 24296 (.node 23789 (.leaf 23594) (.leaf 23789)) (.node 24881 (.leaf 24296) (.node 25739 (.leaf 24881) (.leaf 25739))))) (.node 33344 (.node 30809 (.node 28079 (.leaf 25934) (.leaf 28079)) (.node 32174 (.leaf 30809) (.leaf 32174))) (.node 37049 (.node 36464 (.leaf 33344) (.leaf 36464)) (.node 37673 (.leaf 37049) (.node 38609 (.leaf 37673) (.leaf 38609))))))
private def t10 : Tree := .node 15629 (.node 7814 (.node 2611 (.node 2221 (.node 661 (.leaf 548) (.leaf 661)) (.node 2399 (.leaf 2221) (.leaf 2399))) (.node 4799 (.node 4409 (.leaf 2611) (.leaf 4409)) (.node 5864 (.leaf 4799) (.node 6164 (.leaf 5864) (.leaf 6164))))) (.node 11729 (.node 8819 (.node 8461 (.leaf 7814) (.leaf 8461)) (.node 9599 (.leaf 8819) (.node 11464 (.leaf 9599) (.leaf 11464)))) (.node 12071 (.node 11854 (.leaf 11729) (.leaf 11854)) (.node 12266 (.leaf 12071) (.node 12329 (.leaf 12266) (.leaf 12329)))))) (.node 30188 (.node 24143 (.node 17509 (.node 15949 (.leaf 15629) (.leaf 15949)) (.node 20651 (.leaf 17509) (.node 23459 (.leaf 20651) (.leaf 23459)))) (.node 26954 (.node 24533 (.leaf 24143) (.leaf 24533)) (.node 27149 (.leaf 26954) (.node 27509 (.leaf 27149) (.leaf 27509))))) (.node 33854 (.node 30886 (.node 30383 (.leaf 30188) (.leaf 30383)) (.node 31666 (.leaf 30886) (.node 32624 (.leaf 31666) (.leaf 32624)))) (.node 37304 (.node 35471 (.leaf 33854) (.leaf 35471)) (.node 39029 (.leaf 37304) (.node 40129 (.leaf 39029) (.leaf 40129))))))
private def t12 : Tree := .node 20516 (.node 10286 (.node 1753 (.leaf 278) (.node 7454 (.leaf 1753) (.leaf 7454))) (.node 13219 (.leaf 10286) (.node 13496 (.leaf 13219) (.leaf 13496)))) (.node 24941 (.node 21253 (.leaf 20516) (.node 24104 (.leaf 21253) (.leaf 24104))) (.node 26986 (.leaf 24941) (.node 32429 (.leaf 26986) (.leaf 32429))))
private def t13 : Tree := .node 4406 (.leaf 584) (.leaf 4406)
private def t14 : Tree := .node 16499 (.node 8249 (.leaf 4124) (.leaf 8249)) (.node 23554 (.leaf 16499) (.node 32999 (.leaf 23554) (.leaf 32999)))
private def t16 : Tree := .node 20513 (.node 10061 (.node 4571 (.node 2963 (.node 1091 (.node 524 (.node 179 (.leaf 89) (.node 359 (.leaf 179) (.leaf 359))) (.node 719 (.leaf 524) (.node 1013 (.leaf 719) (.leaf 1013)))) (.node 1861 (.node 1481 (.leaf 1091) (.node 1676 (.leaf 1481) (.leaf 1676))) (.node 1934 (.leaf 1861) (.node 2069 (.leaf 1934) (.leaf 2069))))) (.node 3869 (.node 3548 (.node 3383 (.leaf 2963) (.node 3431 (.leaf 3383) (.leaf 3431))) (.node 3644 (.leaf 3548) (.node 3821 (.leaf 3644) (.leaf 3821)))) (.node 4211 (.node 4016 (.leaf 3869) (.node 4139 (.leaf 4016) (.leaf 4139))) (.node 4523 (.leaf 4211) (.node 4549 (.leaf 4523) (.leaf 4549)))))) (.node 8111 (.node 6863 (.node 5498 (.node 4718 (.leaf 4571) (.node 5303 (.leaf 4718) (.leaf 5303))) (.node 5591 (.leaf 5498) (.node 5888 (.leaf 5591) (.leaf 5888)))) (.node 7594 (.node 7088 (.leaf 6863) (.node 7136 (.leaf 7088) (.leaf 7136))) (.node 7643 (.leaf 7594) (.node 8033 (.leaf 7643) (.leaf 8033))))) (.node 8594 (.node 8279 (.node 8201 (.leaf 8111) (.node 8276 (.leaf 8201) (.leaf 8276))) (.node 8306 (.leaf 8279) (.node 8423 (.leaf 8306) (.leaf 8423)))) (.node 9104 (.node 8648 (.leaf 8594) (.node 9008 (.leaf 8648) (.leaf 9008))) (.node 9788 (.node 9569 (.leaf 9104) (.leaf 9569)) (.node 9818 (.leaf 9788) (.leaf 9818))))))) (.node 15524 (.node 13444 (.node 11183 (.node 10508 (.node 10256 (.leaf 10061) (.node 10319 (.leaf 10256) (.leaf 10319))) (.node 10814 (.leaf 10508) (.node 11036 (.leaf 10814) (.leaf 11036)))) (.node 11933 (.node 11426 (.leaf 11183) (.node 11728 (.leaf 11426) (.leaf 11728))) (.node 12544 (.leaf 11933) (.node 13298 (.leaf 12544) (.leaf 13298))))) (.node 14273 (.node 13951 (.node 13571 (.leaf 13444) (.node 13628 (.leaf 13571) (.leaf 13628))) (.node 14078 (.leaf 13951) (.node 14156 (.leaf 14078) (.leaf 14156)))) (.node 14831 (.node 14341 (.leaf 14273) (.node 14351 (.leaf 14341) (.leaf 14351))) (.node 15131 (.leaf 14831) (.node 15254 (.leaf 15131) (.leaf 15254)))))) (.node 17768 (.node 16553 (.node 16223 (.node 15638 (.leaf 15524) (.node 16001 (.leaf 15638) (.leaf 16001))) (.node 16301 (.leaf 16223) (.node 16369 (.leaf 16301) (.leaf 16369)))) (.node 17189 (.node 16559 (.leaf 16553) (.node 16613 (.leaf 16559) (.leaf 16613))) (.node 17276 (.leaf 17189) (.node 17474 (.leaf 17276) (.leaf 17474))))) (.node 19226 (.node 19031 (.node 17876 (.leaf 17768) (.node 18368 (.leaf 17876) (.leaf 18368))) (.node 19139 (.leaf 19031) (.node 19196 (.leaf 19139) (.leaf 19196)))) (.node 19996 (.node 19616 (.leaf 19226) (.node 19928 (.leaf 19616) (.leaf 19928))) (.node 20191 (.node 20123 (.leaf 19996) (.leaf 20123)) (.node 20318 (.leaf 20191) (.leaf 20318)))))))) (.node 30971 (.node 25271 (.node 23126 (.node 22199 (.node 21629 (.node 20639 (.leaf 20513) (.node 21344 (.leaf 20639) (.leaf 21344))) (.node 22073 (.leaf 21629) (.node 22151 (.leaf 22073) (.leaf 22151)))) (.node 22853 (.node 22684 (.leaf 22199) (.node 22736 (.leaf 22684) (.leaf 22736))) (.node 23038 (.leaf 22853) (.node 23048 (.leaf 23038) (.leaf 23048))))) (.node 24218 (.node 23711 (.node 23321 (.leaf 23126) (.node 23428 (.leaf 23321) (.leaf 23428))) (.node 23918 (.leaf 23711) (.node 23924 (.leaf 23918) (.leaf 23924)))) (.node 24881 (.node 24698 (.leaf 24218) (.node 24701 (.leaf 24698) (.leaf 24701))) (.node 24929 (.leaf 24881) (.node 24998 (.leaf 24929) (.leaf 24998)))))) (.node 28703 (.node 27191 (.node 26051 (.node 25286 (.leaf 25271) (.node 25484 (.leaf 25286) (.leaf 25484))) (.node 26753 (.leaf 26051) (.node 27026 (.leaf 26753) (.leaf 27026)))) (.node 28313 (.node 27416 (.leaf 27191) (.node 28004 (.leaf 27416) (.leaf 28004))) (.node 28339 (.leaf 28313) (.node 28508 (.leaf 28339) (.leaf 28508))))) (.node 29663 (.node 29261 (.node 29083 (.leaf 28703) (.node 29114 (.leaf 29083) (.leaf 29114))) (.node 29278 (.leaf 29261) (.node 29561 (.leaf 29278) (.leaf 29561)))) (.node 30341 (.node 29756 (.leaf 29663) (.node 30263 (.leaf 29756) (.leaf 30263))) (.node 30509 (.node 30458 (.leaf 30341) (.leaf 30458)) (.node 30938 (.leaf 30509) (.leaf 30938))))))) (.node 34949 (.node 32726 (.node 32203 (.node 31459 (.node 31049 (.leaf 30971) (.node 31121 (.leaf 31049) (.leaf 31121))) (.node 31628 (.leaf 31459) (.node 32003 (.leaf 31628) (.leaf 32003)))) (.node 32408 (.node 32336 (.leaf 32203) (.node 32339 (.leaf 32336) (.leaf 32339))) (.node 32486 (.leaf 32408) (.node 32603 (.leaf 32486) (.leaf 32603))))) (.node 34046 (.node 33119 (.node 32798 (.leaf 32726) (.node 32876 (.leaf 32798) (.leaf 32876))) (.node 33266 (.leaf 33119) (.node 33994 (.leaf 33266) (.leaf 33994)))) (.node 34631 (.node 34379 (.leaf 34046) (.node 34553 (.leaf 34379) (.leaf 34553))) (.node 34748 (.node 34733 (.leaf 34631) (.leaf 34733)) (.node 34934 (.leaf 34748) (.leaf 34934)))))) (.node 37751 (.node 36581 (.node 35846 (.node 35528 (.leaf 34949) (.node 35753 (.leaf 35528) (.leaf 35753))) (.node 35918 (.leaf 35846) (.node 36191 (.leaf 35918) (.leaf 36191)))) (.node 37118 (.node 36649 (.leaf 36581) (.node 36776 (.leaf 36649) (.leaf 36776))) (.node 37478 (.leaf 37118) (.node 37571 (.leaf 37478) (.leaf 37571))))) (.node 38393 (.node 38141 (.node 37844 (.leaf 37751) (.node 37868 (.leaf 37844) (.leaf 37868))) (.node 38279 (.leaf 38141) (.node 38336 (.leaf 38279) (.leaf 38336)))) (.node 38936 (.node 38453 (.leaf 38393) (.node 38834 (.leaf 38453) (.leaf 38834))) (.node 39623 (.node 39233 (.leaf 38936) (.leaf 39233)) (.node 39794 (.leaf 39623) (.leaf 39794))))))))
private def t18 : Tree := .node 12869 (.node 5459 (.node 2339 (.node 1169 (.node 584 (.leaf 571) (.leaf 584)) (.node 1559 (.leaf 1169) (.leaf 1559))) (.node 3119 (.node 2729 (.leaf 2339) (.leaf 2729)) (.node 3314 (.leaf 3119) (.node 4679 (.leaf 3314) (.leaf 4679))))) (.node 6629 (.node 6239 (.node 5836 (.leaf 5459) (.leaf 5836)) (.node 6434 (.leaf 6239) (.leaf 6434))) (.node 9359 (.node 6824 (.leaf 6629) (.leaf 6824)) (.node 9736 (.leaf 9359) (.node 10724 (.leaf 9736) (.leaf 10724)))))) (.node 25739 (.node 18719 (.node 13649 (.node 13259 (.leaf 12869) (.leaf 13259)) (.node 13844 (.leaf 13649) (.leaf 13844))) (.node 22034 (.node 18901 (.leaf 18719) (.leaf 18901)) (.node 23594 (.leaf 22034) (.node 23789 (.leaf 23594) (.leaf 23789))))) (.node 34904 (.node 28846 (.node 27299 (.leaf 25739) (.leaf 27299)) (.node 29054 (.leaf 28846) (.node 32174 (.leaf 29054) (.leaf 32174)))) (.node 37231 (.node 36464 (.leaf 34904) (.leaf 36464)) (.node 38609 (.leaf 37231) (.node 40351 (.leaf 38609) (.leaf 40351))))))
private def t19 : Tree := .node 24878 (.node 13316 (.node 12983 (.leaf 6491) (.leaf 12983)) (.node 14348 (.leaf 13316) (.node 21368 (.leaf 14348) (.leaf 21368)))) (.node 27551 (.node 26186 (.leaf 24878) (.node 26633 (.leaf 26186) (.leaf 26633))) (.node 31061 (.leaf 27551) (.node 32816 (.leaf 31061) (.leaf 32816))))
private def t20 : Tree := .node 18446 (.node 8813 (.node 4406 (.node 2891 (.node 623 (.leaf 311) (.leaf 623)) (.node 3284 (.leaf 2891) (.leaf 3284))) (.node 5783 (.node 5504 (.leaf 4406) (.leaf 5504)) (.node 6569 (.leaf 5783) (.leaf 6569)))) (.node 11564 (.node 10568 (.node 9398 (.leaf 8813) (.leaf 9398)) (.node 11009 (.leaf 10568) (.leaf 11009))) (.node 12548 (.node 12401 (.leaf 11564) (.leaf 12401)) (.node 16886 (.leaf 12548) (.leaf 16886))))) (.node 26041 (.node 23129 (.node 19478 (.node 18731 (.leaf 18446) (.leaf 18731)) (.node 22019 (.leaf 19478) (.leaf 22019))) (.node 25076 (.node 24803 (.leaf 23129) (.leaf 24803)) (.node 25661 (.leaf 25076) (.leaf 25661)))) (.node 30116 (.node 26651 (.node 26159 (.leaf 26041) (.leaf 26159)) (.node 28898 (.leaf 26651) (.leaf 28898))) (.node 34384 (.node 33773 (.leaf 30116) (.leaf 33773)) (.node 36893 (.leaf 34384) (.node 37463 (.leaf 36893) (.leaf 37463))))))
private def t22 : Tree := .node 18329 (.node 11101 (.node 9164 (.leaf 7994) (.leaf 9164)) (.node 15989 (.leaf 11101) (.leaf 15989))) (.node 32564 (.node 24374 (.leaf 18329) (.leaf 24374)) (.node 36659 (.leaf 32564) (.leaf 36659)))
private def t23 : Tree := .node 34571 (.leaf 28388) (.leaf 34571)
private def t24 : Tree := .node 28304 (.node 15854 (.node 8999 (.node 3664 (.leaf 2884) (.node 6901 (.leaf 3664) (.leaf 6901))) (.node 13804 (.leaf 8999) (.node 14669 (.leaf 13804) (.leaf 14669)))) (.node 20294 (.node 17821 (.leaf 15854) (.node 19364 (.leaf 17821) (.leaf 19364))) (.node 22664 (.leaf 20294) (.node 23444 (.leaf 22664) (.leaf 23444))))) (.node 38569 (.node 32099 (.node 30059 (.leaf 28304) (.node 31709 (.leaf 30059) (.leaf 31709))) (.node 33584 (.leaf 32099) (.node 38179 (.leaf 33584) (.leaf 38179)))) (.node 40094 (.node 39466 (.leaf 38569) (.node 39661 (.leaf 39466) (.leaf 39661))) (.node 40424 (.leaf 40094) (.node 40589 (.leaf 40424) (.leaf 40589)))))
private def t25 : Tree := .node 16028 (.node 10178 (.node 9203 (.leaf 4601) (.leaf 9203)) (.node 12128 (.leaf 10178) (.node 14546 (.leaf 12128) (.leaf 14546)))) (.node 29093 (.node 25466 (.leaf 16028) (.node 26441 (.leaf 25466) (.leaf 26441))) (.node 39038 (.leaf 29093) (.node 39896 (.leaf 39038) (.leaf 39896))))
private def t26 : Tree := .node 28078 (.node 16573 (.node 10333 (.leaf 9131) (.leaf 10333)) (.node 26128 (.leaf 16573) (.leaf 26128))) (.node 34286 (.node 29021 (.leaf 28078) (.leaf 29021)) (.node 35261 (.leaf 34286) (.node 36821 (.leaf 35261) (.leaf 36821))))
private def t28 : Tree := .node 13124 (.leaf 11744) (.node 26249 (.leaf 13124) (.leaf 26249))
private def t30 : Tree := .node 23756 (.leaf 5068) (.leaf 23756)
private def t32 : Tree := .node 18329 (.node 9164 (.node 5248 (.node 2488 (.node 1198 (.node 701 (.leaf 683) (.leaf 701)) (.node 1403 (.leaf 1198) (.node 1706 (.leaf 1403) (.leaf 1706)))) (.node 3413 (.node 3403 (.leaf 2488) (.leaf 3403)) (.node 3808 (.leaf 3413) (.node 4601 (.leaf 3808) (.leaf 4601))))) (.node 6898 (.node 6338 (.node 5413 (.leaf 5248) (.leaf 5413)) (.node 6434 (.leaf 6338) (.node 6808 (.leaf 6434) (.leaf 6808)))) (.node 7721 (.node 7093 (.leaf 6898) (.leaf 7093)) (.node 8023 (.leaf 7721) (.node 8083 (.leaf 8023) (.leaf 8083)))))) (.node 12884 (.node 10784 (.node 9541 (.node 9203 (.leaf 9164) (.leaf 9203)) (.node 10498 (.leaf 9541) (.node 10663 (.leaf 10498) (.leaf 10663)))) (.node 12208 (.node 10828 (.leaf 10784) (.leaf 10828)) (.node 12271 (.leaf 12208) (.node 12869 (.leaf 12271) (.leaf 12869))))) (.node 14188 (.node 13723 (.node 13514 (.leaf 12884) (.leaf 13514)) (.node 13798 (.leaf 13723) (.node 14143 (.leaf 13798) (.leaf 14143)))) (.node 16574 (.node 15443 (.leaf 14188) (.node 16168 (.leaf 15443) (.leaf 16168))) (.node 17111 (.leaf 16574) (.node 17354 (.leaf 17111) (.leaf 17354))))))) (.node 28888 (.node 24418 (.node 21328 (.node 20294 (.node 19918 (.leaf 18329) (.leaf 19918)) (.node 20378 (.leaf 20294) (.node 20998 (.leaf 20378) (.leaf 20998)))) (.node 23594 (.node 23546 (.leaf 21328) (.leaf 23546)) (.node 23923 (.leaf 23594) (.node 24296 (.leaf 23923) (.leaf 24296))))) (.node 27134 (.node 25544 (.node 25423 (.leaf 24418) (.leaf 25423)) (.node 25708 (.leaf 25544) (.node 25769 (.leaf 25708) (.leaf 25769)))) (.node 27598 (.node 27238 (.leaf 27134) (.node 27448 (.leaf 27238) (.leaf 27448))) (.node 28274 (.leaf 27598) (.node 28664 (.leaf 28274) (.leaf 28664)))))) (.node 34709 (.node 32473 (.node 29236 (.node 29054 (.leaf 28888) (.leaf 29054)) (.node 30566 (.leaf 29236) (.node 32174 (.leaf 30566) (.leaf 32174)))) (.node 33944 (.node 33149 (.leaf 32473) (.leaf 33149)) (.node 34223 (.leaf 33944) (.node 34514 (.leaf 34223) (.leaf 34514))))) (.node 37634 (.node 35138 (.node 34904 (.leaf 34709) (.leaf 34904)) (.node 36464 (.leaf 35138) (.node 37621 (.leaf 36464) (.leaf 37621)))) (.node 39194 (.node 37946 (.leaf 37634) (.node 38609 (.leaf 37946) (.leaf 38609))) (.node 39989 (.leaf 39194) (.node 40589 (.leaf 39989) (.leaf 40589)))))))
private def t33 : Tree := .node 21173 (.node 14414 (.node 7109 (.node 4574 (.node 3554 (.leaf 854) (.leaf 3554)) (.node 4814 (.leaf 4574) (.node 5906 (.leaf 4814) (.leaf 5906)))) (.node 10586 (.node 9149 (.leaf 7109) (.node 9629 (.leaf 9149) (.leaf 9629))) (.node 11813 (.leaf 10586) (.node 14219 (.leaf 11813) (.leaf 14219))))) (.node 17084 (.node 16259 (.node 15854 (.leaf 14414) (.node 16124 (.leaf 15854) (.leaf 16124))) (.node 16688 (.leaf 16259) (.node 16904 (.leaf 16688) (.leaf 16904)))) (.node 18974 (.node 18299 (.leaf 17084) (.node 18314 (.leaf 18299) (.leaf 18314))) (.node 19946 (.leaf 18974) (.node 20804 (.leaf 19946) (.leaf 20804)))))) (.node 31769 (.node 28829 (.node 27584 (.node 22664 (.leaf 21173) (.node 22784 (.leaf 22664) (.leaf 22784))) (.node 28304 (.leaf 27584) (.node 28439 (.leaf 28304) (.leaf 28439)))) (.node 29948 (.node 29534 (.leaf 28829) (.node 29864 (.leaf 29534) (.leaf 29864))) (.node 30779 (.leaf 29948) (.node 31709 (.leaf 30779) (.leaf 31709))))) (.node 35351 (.node 34169 (.node 32249 (.leaf 31769) (.node 33809 (.leaf 32249) (.leaf 33809))) (.node 35144 (.leaf 34169) (.node 35309 (.leaf 35144) (.leaf 35309)))) (.node 37949 (.node 36578 (.leaf 35351) (.node 36599 (.leaf 36578) (.leaf 36599))) (.node 38666 (.leaf 37949) (.node 39893 (.leaf 38666) (.leaf 39893))))))
private def t34 : Tree := .node 22541 (.node 12596 (.node 8111 (.node 4406 (.node 3626 (.node 3304 (.leaf 3148) (.leaf 3304)) (.node 3821 (.leaf 3626) (.leaf 3821))) (.node 6746 (.node 5381 (.leaf 4406) (.leaf 5381)) (.node 7789 (.leaf 6746) (.leaf 7789)))) (.node 10451 (.node 8696 (.node 8306 (.leaf 8111) (.leaf 8306)) (.node 8813 (.leaf 8696) (.leaf 8813))) (.node 12118 (.node 12011 (.leaf 10451) (.leaf 12011)) (.node 12128 (.leaf 12118) (.leaf 12128))))) (.node 17588 (.node 15131 (.node 14156 (.node 13961 (.leaf 12596) (.leaf 13961)) (.node 14741 (.leaf 14156) (.leaf 14741))) (.node 16759 (.node 16106 (.leaf 15131) (.leaf 16106)) (.node 17471 (.leaf 16759) (.leaf 17471)))) (.node 20074 (.node 19226 (.node 18446 (.leaf 17588) (.leaf 18446)) (.node 20006 (.leaf 19226) (.leaf 20006))) (.node 20981 (.node 20591 (.leaf 20074) (.leaf 20591)) (.node 21566 (.leaf 20981) (.leaf 21566)))))) (.node 31316 (.node 27026 (.node 25271 (.node 23126 (.node 22736 (.leaf 22541) (.leaf 22736)) (.node 25183 (.leaf 23126) (.leaf 25183))) (.node 26441 (.node 25466 (.leaf 25271) (.leaf 25466)) (.node 26753 (.leaf 26441) (.leaf 26753)))) (.node 29171 (.node 27611 (.node 27416 (.leaf 27026) (.leaf 27416)) (.node 28976 (.leaf 27611) (.leaf 28976))) (.node 29756 (.node 29561 (.leaf 29171) (.leaf 29561)) (.node 29824 (.leaf 29756) (.leaf 29824))))) (.node 36191 (.node 34046 (.node 32291 (.node 31706 (.leaf 31316) (.leaf 31706)) (.node 33851 (.leaf 32291) (.leaf 33851))) (.node 34631 (.node 34436 (.leaf 34046) (.leaf 34436)) (.node 35411 (.leaf 34631) (.leaf 35411)))) (.node 37166 (.node 36688 (.node 36581 (.leaf 36191) (.leaf 36581)) (.node 36776 (.leaf 36688) (.leaf 36776))) (.node 40598 (.node 37751 (.leaf 37166) (.leaf 37751)) (.node 40676 (.leaf 40598) (.leaf 40676))))))
private def t36 : Tree := .node 27913 (.node 13358 (.node 11729 (.leaf 5864) (.leaf 11729)) (.node 19573 (.leaf 13358) (.node 23459 (.leaf 19573) (.leaf 23459)))) (.node 30163 (.node 28118 (.leaf 27913) (.leaf 28118)) (.node 34436 (.leaf 30163) (.node 39148 (.leaf 34436) (.leaf 39148))))
private def t37 : Tree := .node 13049 (.node 11444 (.leaf 6524) (.leaf 11444)) (.node 22889 (.leaf 13049) (.node 26099 (.leaf 22889) (.leaf 26099)))
private def t38 : Tree := .node 31628 (.node 16886 (.node 13571 (.leaf 11036) (.node 16496 (.leaf 13571) (.leaf 16496))) (.node 23711 (.leaf 16886) (.node 26441 (.leaf 23711) (.leaf 26441)))) (.node 38141 (.node 34933 (.leaf 31628) (.node 36191 (.leaf 34933) (.leaf 36191))) (.node 39574 (.leaf 38141) (.node 39896 (.leaf 39574) (.leaf 39896))))
private def t40 : Tree := .node 15683 (.node 6394 (.node 4483 (.node 4054 (.node 2666 (.leaf 1129) (.leaf 2666)) (.node 4226 (.leaf 4054) (.node 4331 (.leaf 4226) (.leaf 4331)))) (.node 5216 (.node 4639 (.leaf 4483) (.node 4646 (.leaf 4639) (.leaf 4646))) (.node 5848 (.leaf 5216) (.node 6086 (.leaf 5848) (.leaf 6086))))) (.node 11486 (.node 9701 (.node 7196 (.leaf 6394) (.node 7841 (.leaf 7196) (.leaf 7841))) (.node 11156 (.leaf 9701) (.node 11351 (.leaf 11156) (.leaf 11351)))) (.node 12868 (.node 11831 (.leaf 11486) (.node 12821 (.leaf 11831) (.leaf 12821))) (.node 13031 (.leaf 12868) (.node 14318 (.leaf 13031) (.leaf 14318)))))) (.node 26681 (.node 18761 (.node 16541 (.node 16151 (.leaf 15683) (.leaf 16151)) (.node 17096 (.leaf 16541) (.node 18296 (.leaf 17096) (.leaf 18296)))) (.node 21806 (.node 20516 (.leaf 18761) (.node 21236 (.leaf 20516) (.leaf 21236))) (.node 22703 (.leaf 21806) (.node 22976 (.leaf 22703) (.leaf 22976))))) (.node 32726 (.node 29833 (.node 27536 (.leaf 26681) (.node 28811 (.leaf 27536) (.leaf 28811))) (.node 30161 (.leaf 29833) (.node 32563 (.leaf 30161) (.leaf 32563)))) (.node 38561 (.node 33499 (.leaf 32726) (.node 35531 (.leaf 33499) (.leaf 35531))) (.node 39161 (.leaf 38561) (.node 40721 (.leaf 39161) (.leaf 40721))))))
private def t42 : Tree := .node 23164 (.node 16261 (.node 11581 (.leaf 5029) (.leaf 11581)) (.node 16339 (.leaf 16261) (.node 18679 (.leaf 16339) (.leaf 18679)))) (.node 28546 (.node 25231 (.leaf 23164) (.leaf 25231)) (.node 32524 (.leaf 28546) (.node 34591 (.leaf 32524) (.leaf 34591))))
private def t43 : Tree := .node 7721 (.node 3236 (.leaf 1676) (.leaf 3236)) (.node 10841 (.leaf 7721) (.node 19031 (.leaf 10841) (.leaf 19031)))
private def t44 : Tree := .node 8149 (.node 7346 (.leaf 1736) (.node 7841 (.leaf 7346) (.leaf 7841))) (.node 20051 (.node 19061 (.leaf 8149) (.leaf 19061)) (.node 29723 (.leaf 20051) (.leaf 29723)))
private def t46 : Tree := .node 34201 (.leaf 27649) (.leaf 34201)
private def t47 : Tree := .leaf 36386
private def t48 : Tree := .node 30526 (.node 3226 (.leaf 2056) (.node 25846 (.leaf 3226) (.leaf 25846))) (.node 37156 (.leaf 30526) (.node 39496 (.leaf 37156) (.leaf 39496)))
private def t50 : Tree := .node 20279 (.node 9164 (.node 5069 (.node 3314 (.node 2534 (.leaf 974) (.leaf 2534)) (.node 3704 (.leaf 3314) (.leaf 3704))) (.node 7994 (.node 7019 (.leaf 5069) (.leaf 7019)) (.node 8969 (.leaf 7994) (.leaf 8969)))) (.node 14039 (.node 11114 (.node 10139 (.leaf 9164) (.leaf 10139)) (.node 11309 (.leaf 11114) (.leaf 11309))) (.node 17354 (.node 15404 (.leaf 14039) (.leaf 15404)) (.node 17939 (.leaf 17354) (.node 18329 (.leaf 17939) (.leaf 18329)))))) (.node 29054 (.node 22229 (.node 21644 (.node 20864 (.leaf 20279) (.leaf 20864)) (.node 22034 (.leaf 21644) (.leaf 22034))) (.node 24374 (.node 24179 (.leaf 22229) (.leaf 24179)) (.node 25934 (.leaf 24374) (.node 28079 (.leaf 25934) (.leaf 28079))))) (.node 33344 (.node 31199 (.node 30809 (.leaf 29054) (.leaf 30809)) (.node 32564 (.leaf 31199) (.leaf 32564))) (.node 36659 (.node 34904 (.leaf 33344) (.leaf 34904)) (.node 37049 (.leaf 36659) (.node 40559 (.leaf 37049) (.leaf 40559))))))
private def t54 : Tree := .node 29444 (.node 18134 (.node 17549 (.leaf 8774) (.leaf 17549)) (.node 24764 (.leaf 18134) (.leaf 24764))) (.node 35099 (.node 32759 (.leaf 29444) (.leaf 32759)) (.node 36269 (.leaf 35099) (.leaf 36269)))
private def t56 : Tree := .node 19529 (.node 8009 (.node 4604 (.node 449 (.leaf 224) (.node 2264 (.leaf 449) (.leaf 2264))) (.node 5894 (.node 5669 (.leaf 4604) (.leaf 5669)) (.node 6494 (.leaf 5894) (.leaf 6494)))) (.node 9959 (.node 9209 (.leaf 8009) (.node 9764 (.leaf 9209) (.leaf 9764))) (.node 12989 (.node 11339 (.leaf 9959) (.leaf 11339)) (.node 16019 (.leaf 12989) (.leaf 16019))))) (.node 25979 (.node 21509 (.node 19919 (.leaf 19529) (.node 20489 (.leaf 19919) (.leaf 20489))) (.node 23324 (.node 22679 (.leaf 21509) (.leaf 22679)) (.node 23624 (.leaf 23324) (.leaf 23624)))) (.node 32189 (.node 29654 (.node 29294 (.leaf 25979) (.leaf 29294)) (.node 32039 (.leaf 29654) (.leaf 32039))) (.node 37364 (.node 33974 (.leaf 32189) (.leaf 33974)) (.node 39059 (.leaf 37364) (.leaf 39059)))))
private def t58 : Tree := .node 18328 (.node 12478 (.leaf 6238) (.leaf 12478)) (.node 24958 (.leaf 18328) (.node 36658 (.leaf 24958) (.leaf 36658)))
private def t59 : Tree := .node 30224 (.node 19694 (.leaf 17744) (.leaf 19694)) (.node 35489 (.leaf 30224) (.node 39389 (.leaf 35489) (.leaf 39389)))
private def t60 : Tree := .node 17984 (.node 14684 (.leaf 13859) (.leaf 14684)) (.node 27719 (.leaf 17984) (.node 29369 (.leaf 27719) (.leaf 29369)))
private def t62 : Tree := .leaf 40753
private def t63 : Tree := .leaf 40754
private def treeFn : ℕ → Tree
  | 2 => t2
  | 3 => t3
  | 4 => t4
  | 6 => t6
  | 7 => t7
  | 8 => t8
  | 9 => t9
  | 10 => t10
  | 12 => t12
  | 13 => t13
  | 14 => t14
  | 16 => t16
  | 18 => t18
  | 19 => t19
  | 20 => t20
  | 22 => t22
  | 23 => t23
  | 24 => t24
  | 25 => t25
  | 26 => t26
  | 28 => t28
  | 30 => t30
  | 32 => t32
  | 33 => t33
  | 34 => t34
  | 36 => t36
  | 37 => t37
  | 38 => t38
  | 40 => t40
  | 42 => t42
  | 43 => t43
  | 44 => t44
  | 46 => t46
  | 47 => t47
  | 48 => t48
  | 50 => t50
  | 54 => t54
  | 56 => t56
  | 58 => t58
  | 59 => t59
  | 60 => t60
  | 62 => t62
  | 63 => t63
  | _ => .nil
private theorem hinit : (treeFn 63).mem 40754 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c2 : closedMask 40755 liveFn spFn treeFn 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c3 : closedMask 40755 liveFn spFn treeFn 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c4 : closedMask 40755 liveFn spFn treeFn 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c6 : closedMask 40755 liveFn spFn treeFn 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c7 : closedMask 40755 liveFn spFn treeFn 7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c8 : closedMask 40755 liveFn spFn treeFn 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c9 : closedMask 40755 liveFn spFn treeFn 9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c10 : closedMask 40755 liveFn spFn treeFn 10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c12 : closedMask 40755 liveFn spFn treeFn 12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c13 : closedMask 40755 liveFn spFn treeFn 13 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c14 : closedMask 40755 liveFn spFn treeFn 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c16 : closedMask 40755 liveFn spFn treeFn 16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c18 : closedMask 40755 liveFn spFn treeFn 18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c19 : closedMask 40755 liveFn spFn treeFn 19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c20 : closedMask 40755 liveFn spFn treeFn 20 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c22 : closedMask 40755 liveFn spFn treeFn 22 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c23 : closedMask 40755 liveFn spFn treeFn 23 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c24 : closedMask 40755 liveFn spFn treeFn 24 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c25 : closedMask 40755 liveFn spFn treeFn 25 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c26 : closedMask 40755 liveFn spFn treeFn 26 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c28 : closedMask 40755 liveFn spFn treeFn 28 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c30 : closedMask 40755 liveFn spFn treeFn 30 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c32 : closedMask 40755 liveFn spFn treeFn 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c33 : closedMask 40755 liveFn spFn treeFn 33 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c34 : closedMask 40755 liveFn spFn treeFn 34 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c36 : closedMask 40755 liveFn spFn treeFn 36 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c37 : closedMask 40755 liveFn spFn treeFn 37 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c38 : closedMask 40755 liveFn spFn treeFn 38 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c40 : closedMask 40755 liveFn spFn treeFn 40 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c42 : closedMask 40755 liveFn spFn treeFn 42 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c43 : closedMask 40755 liveFn spFn treeFn 43 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c44 : closedMask 40755 liveFn spFn treeFn 44 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c46 : closedMask 40755 liveFn spFn treeFn 46 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c47 : closedMask 40755 liveFn spFn treeFn 47 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c48 : closedMask 40755 liveFn spFn treeFn 48 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c50 : closedMask 40755 liveFn spFn treeFn 50 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c54 : closedMask 40755 liveFn spFn treeFn 54 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c56 : closedMask 40755 liveFn spFn treeFn 56 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c58 : closedMask 40755 liveFn spFn treeFn 58 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c59 : closedMask 40755 liveFn spFn treeFn 59 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c60 : closedMask 40755 liveFn spFn treeFn 60 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c62 : closedMask 40755 liveFn spFn treeFn 62 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c63 : closedMask 40755 liveFn spFn treeFn 63 = true := by decide +kernel
private theorem hclosed : ∀ m, 1 ≤ m → m < 64 → closedMask 40755 liveFn spFn treeFn m = true := by
  intro m hm1 hm64
  interval_cases m
  · rfl
  · exact c2
  · exact c3
  · exact c4
  · rfl
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · rfl
  · exact c12
  · exact c13
  · exact c14
  · rfl
  · exact c16
  · rfl
  · exact c18
  · exact c19
  · exact c20
  · rfl
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · rfl
  · exact c28
  · rfl
  · exact c30
  · rfl
  · exact c32
  · exact c33
  · exact c34
  · rfl
  · exact c36
  · exact c37
  · exact c38
  · rfl
  · exact c40
  · rfl
  · exact c42
  · exact c43
  · exact c44
  · rfl
  · exact c46
  · exact c47
  · exact c48
  · rfl
  · exact c50
  · rfl
  · rfl
  · rfl
  · exact c54
  · rfl
  · exact c56
  · rfl
  · exact c58
  · exact c59
  · exact c60
  · rfl
  · exact c62
  · exact c63
private theorem hbase : ∀ x, x % 3 = 2 → x % 5 = 4 → x % 11 = 10 → x % 13 = 12 → x % 19 = 18 → x % 40755 = 40754 := by
  intro x h3 h5 h11 h13 h19
  have d3 : 3 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h3
  have d5 : 5 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h5
  have d11 : 11 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h11
  have d13 : 13 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h13
  have d19 : 19 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h19
  have d15 : 15 ∣ x + 1 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd d3 d5
  have d165 : 165 ∣ x + 1 := (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd d15 d11
  have d2145 : 2145 ∣ x + 1 := (by decide : Nat.Coprime 165 13).mul_dvd_of_dvd_of_dvd d165 d13
  have d40755 : 40755 ∣ x + 1 := (by decide : Nat.Coprime 2145 19).mul_dvd_of_dvd_of_dvd d2145 d19
  exact mod_eq_pred_of_dvd_succ (by decide) d40755
theorem solve {n : ℕ} (hs : Squarefree n) (hcard : n.primeFactors.card = 299) : OeisA245211.a n ≠ n :=
  walk_impossible (by decide) ps rfl hprod hcert 40755 (by decide) (by decide) (by decide)
    liveFn (by intro x ⟨h3, h5, h11, h13, h19⟩; simp only [liveFn, Bool.and_eq_true, decide_eq_true_eq]; rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 40755)]; rw [Nat.mod_mod_of_dvd x (by decide : 5 ∣ 40755)]; rw [Nat.mod_mod_of_dvd x (by decide : 11 ∣ 40755)]; rw [Nat.mod_mod_of_dvd x (by decide : 13 ∣ 40755)]; rw [Nat.mod_mod_of_dvd x (by decide : 19 ∣ 40755)]; simp_all)
    spFn hsp treeFn hinit hbase hclosed hs hcard
end Case299

namespace Case355
private def ps : List ℕ := [3, 11, 56409643, 13952598148481, 15524635883992211, 182013944029916253984850599290949064721089587458906809918552581277361]
private theorem hprod : ps.prod = 2 ^ 355 + 1 := by decide +kernel
private theorem hcert : ∀ p ∈ ps, Nat.Prime p := certified (by decide +kernel)
private def liveFn (x : ℕ) : Bool := decide (x % 3 ≠ 0) && decide (x % 5 ≠ 0) && decide (x % 11 ≠ 0) && decide (x % 13 ≠ 0) && decide (x % 19 ≠ 0)
private def spFn : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 11
  | 3 => 33
  | 4 => 4723
  | 5 => 14169
  | 6 => 11198
  | 7 => 33594
  | 8 => 3281
  | 9 => 9843
  | 10 => 36091
  | 11 => 26763
  | 12 => 9263
  | 13 => 27789
  | 14 => 20383
  | 15 => 20394
  | 16 => 5696
  | 17 => 17088
  | 18 => 21901
  | 19 => 24948
  | 20 => 3908
  | 21 => 11724
  | 22 => 2233
  | 23 => 6699
  | 24 => 22786
  | 25 => 27603
  | 26 => 6116
  | 27 => 18348
  | 28 => 25078
  | 29 => 34479
  | 30 => 31328
  | 31 => 12474
  | 32 => 38426
  | 33 => 33768
  | 34 => 15136
  | 35 => 4653
  | 36 => 3983
  | 37 => 11949
  | 38 => 3058
  | 39 => 9174
  | 40 => 20491
  | 41 => 20718
  | 42 => 21626
  | 43 => 24123
  | 44 => 26623
  | 45 => 39114
  | 46 => 7568
  | 47 => 22704
  | 48 => 20146
  | 49 => 19683
  | 50 => 17831
  | 51 => 12738
  | 52 => 27388
  | 53 => 654
  | 54 => 15983
  | 55 => 7194
  | 56 => 35171
  | 57 => 24003
  | 58 => 20086
  | 59 => 19503
  | 60 => 36008
  | 61 => 26514
  | 62 => 29293
  | 63 => 6369
  | _ => 1
private theorem hsp : ∀ m < 64, spFn m = subProd ps 40755 m := by decide +kernel
private def t1 : Tree := .node 21776 (.node 11993 (.node 5996 (.node 3158 (.node 938 (.node 398 (.node 263 (.leaf 131) (.node 371 (.leaf 263) (.leaf 371))) (.node 701 (.leaf 398) (.node 743 (.leaf 701) (.leaf 743)))) (.node 2066 (.node 1403 (.leaf 938) (.node 1601 (.leaf 1403) (.leaf 1601))) (.node 2768 (.node 2198 (.leaf 2066) (.leaf 2198)) (.node 2798 (.leaf 2768) (.leaf 2798))))) (.node 4016 (.node 3203 (.node 3161 (.leaf 3158) (.node 3176 (.leaf 3161) (.leaf 3176))) (.node 3428 (.node 3326 (.leaf 3203) (.leaf 3326)) (.node 3911 (.leaf 3428) (.leaf 3911)))) (.node 4841 (.node 4031 (.leaf 4016) (.node 4736 (.leaf 4031) (.leaf 4736))) (.node 5858 (.node 4973 (.leaf 4841) (.leaf 4973)) (.node 5936 (.leaf 5858) (.leaf 5936)))))) (.node 8603 (.node 7361 (.node 6653 (.node 6353 (.leaf 5996) (.node 6398 (.leaf 6353) (.leaf 6398))) (.node 6758 (.leaf 6653) (.node 6998 (.leaf 6758) (.leaf 6998)))) (.node 7958 (.node 7781 (.leaf 7361) (.node 7823 (.leaf 7781) (.leaf 7823))) (.node 8033 (.node 8006 (.leaf 7958) (.leaf 8006)) (.node 8306 (.leaf 8033) (.leaf 8306))))) (.node 10841 (.node 10058 (.node 8678 (.leaf 8603) (.node 9683 (.leaf 8678) (.leaf 9683))) (.node 10568 (.node 10316 (.leaf 10058) (.leaf 10316)) (.node 10838 (.leaf 10568) (.leaf 10838)))) (.node 11321 (.node 10961 (.leaf 10841) (.node 11261 (.leaf 10961) (.leaf 11261))) (.node 11873 (.node 11606 (.leaf 11321) (.leaf 11606)) (.node 11981 (.leaf 11873) (.leaf 11981))))))) (.node 16436 (.node 14078 (.node 12698 (.node 12308 (.node 12098 (.leaf 11993) (.node 12191 (.leaf 12098) (.leaf 12191))) (.node 12566 (.leaf 12308) (.node 12596 (.leaf 12566) (.leaf 12596)))) (.node 13301 (.node 12878 (.leaf 12698) (.node 13121 (.leaf 12878) (.leaf 13121))) (.node 13751 (.node 13658 (.leaf 13301) (.leaf 13658)) (.node 14048 (.leaf 13751) (.leaf 14048))))) (.node 15668 (.node 14723 (.node 14093 (.leaf 14078) (.node 14291 (.leaf 14093) (.leaf 14291))) (.node 15068 (.node 14978 (.leaf 14723) (.leaf 14978)) (.node 15563 (.leaf 15068) (.leaf 15563)))) (.node 15896 (.node 15878 (.leaf 15668) (.node 15881 (.leaf 15878) (.leaf 15881))) (.node 16358 (.node 16013 (.leaf 15896) (.leaf 16013)) (.node 16391 (.leaf 16358) (.leaf 16391)))))) (.node 19568 (.node 18158 (.node 17063 (.node 16613 (.leaf 16436) (.node 16856 (.leaf 16613) (.leaf 16856))) (.node 17843 (.node 17291 (.leaf 17063) (.leaf 17291)) (.node 18008 (.leaf 17843) (.leaf 18008)))) (.node 18716 (.node 18428 (.leaf 18158) (.node 18638 (.leaf 18428) (.leaf 18638))) (.node 19166 (.node 18851 (.leaf 18716) (.leaf 18851)) (.node 19328 (.leaf 19166) (.leaf 19328))))) (.node 20576 (.node 19898 (.node 19718 (.leaf 19568) (.node 19781 (.leaf 19718) (.leaf 19781))) (.node 20336 (.node 20021 (.leaf 19898) (.leaf 20021)) (.node 20426 (.leaf 20336) (.leaf 20426)))) (.node 20846 (.node 20633 (.leaf 20576) (.node 20798 (.leaf 20633) (.leaf 20798))) (.node 21728 (.node 21683 (.leaf 20846) (.leaf 21683)) (.node 21761 (.leaf 21728) (.leaf 21761)))))))) (.node 31241 (.node 26603 (.node 24356 (.node 23213 (.node 22523 (.node 22091 (.leaf 21776) (.node 22478 (.leaf 22091) (.leaf 22478))) (.node 22643 (.leaf 22523) (.node 23108 (.leaf 22643) (.leaf 23108)))) (.node 23576 (.node 23306 (.leaf 23213) (.node 23498 (.leaf 23306) (.leaf 23498))) (.node 23876 (.node 23756 (.leaf 23576) (.leaf 23756)) (.node 24038 (.leaf 23876) (.leaf 24038))))) (.node 25661 (.node 25133 (.node 24383 (.leaf 24356) (.node 24716 (.leaf 24383) (.leaf 24716))) (.node 25406 (.node 25193 (.leaf 25133) (.leaf 25193)) (.node 25646 (.leaf 25406) (.leaf 25646)))) (.node 26243 (.node 25796 (.leaf 25661) (.node 26108 (.leaf 25796) (.leaf 26108))) (.node 26531 (.node 26426 (.leaf 26243) (.leaf 26426)) (.node 26558 (.leaf 26531) (.leaf 26558)))))) (.node 28583 (.node 27503 (.node 26978 (.node 26726 (.leaf 26603) (.node 26816 (.leaf 26726) (.leaf 26816))) (.node 27206 (.leaf 26978) (.node 27416 (.leaf 27206) (.leaf 27416)))) (.node 27866 (.node 27728 (.leaf 27503) (.node 27758 (.leaf 27728) (.leaf 27758))) (.node 28211 (.node 28118 (.leaf 27866) (.leaf 28118)) (.node 28316 (.leaf 28211) (.leaf 28316))))) (.node 30236 (.node 29591 (.node 28781 (.leaf 28583) (.node 29456 (.leaf 28781) (.leaf 29456))) (.node 30038 (.node 29696 (.leaf 29591) (.leaf 29696)) (.node 30161 (.leaf 30038) (.leaf 30161)))) (.node 30458 (.node 30326 (.leaf 30236) (.node 30383 (.leaf 30326) (.leaf 30383))) (.node 30548 (.node 30518 (.leaf 30458) (.leaf 30518)) (.node 30776 (.leaf 30548) (.leaf 30776))))))) (.node 36626 (.node 33656 (.node 32498 (.node 31793 (.node 31751 (.leaf 31241) (.node 31763 (.leaf 31751) (.leaf 31763))) (.node 31931 (.leaf 31793) (.node 32126 (.leaf 31931) (.leaf 32126)))) (.node 32873 (.node 32783 (.leaf 32498) (.node 32798 (.leaf 32783) (.leaf 32798))) (.node 33356 (.node 33236 (.leaf 32873) (.leaf 33236)) (.node 33431 (.leaf 33356) (.leaf 33431))))) (.node 34583 (.node 34241 (.node 33698 (.leaf 33656) (.node 33866 (.leaf 33698) (.leaf 33866))) (.node 34388 (.node 34256 (.leaf 34241) (.leaf 34256)) (.node 34436 (.leaf 34388) (.leaf 34436)))) (.node 35588 (.node 35078 (.leaf 34583) (.node 35396 (.leaf 35078) (.leaf 35396))) (.node 35846 (.node 35636 (.leaf 35588) (.leaf 35636)) (.node 36488 (.leaf 35846) (.leaf 36488)))))) (.node 38378 (.node 37703 (.node 37013 (.node 36668 (.leaf 36626) (.node 36776 (.leaf 36668) (.leaf 36776))) (.node 37298 (.node 37226 (.leaf 37013) (.leaf 37226)) (.node 37571 (.leaf 37298) (.leaf 37571)))) (.node 38048 (.node 37916 (.leaf 37703) (.node 38021 (.leaf 37916) (.leaf 38021))) (.node 38273 (.node 38153 (.leaf 38048) (.leaf 38153)) (.node 38333 (.leaf 38273) (.leaf 38333))))) (.node 39566 (.node 38963 (.node 38678 (.leaf 38378) (.node 38711 (.leaf 38678) (.leaf 38711))) (.node 39401 (.node 39218 (.leaf 38963) (.leaf 39218)) (.node 39563 (.leaf 39401) (.leaf 39563)))) (.node 39836 (.node 39638 (.leaf 39566) (.node 39716 (.leaf 39638) (.leaf 39716))) (.node 40043 (.node 39986 (.leaf 39836) (.leaf 39986)) (.node 40673 (.leaf 40043) (.leaf 40673))))))))
private def t2 : Tree := .node 18046 (.node 7439 (.node 3164 (.node 1544 (.node 1036 (.node 329 (.node 164 (.leaf 101) (.leaf 164)) (.node 556 (.leaf 329) (.leaf 556))) (.node 1184 (.node 1099 (.leaf 1036) (.leaf 1099)) (.node 1409 (.leaf 1184) (.leaf 1409)))) (.node 2819 (.node 2369 (.node 1844 (.leaf 1544) (.leaf 1844)) (.node 2564 (.leaf 2369) (.leaf 2564))) (.node 2984 (.node 2836 (.leaf 2819) (.leaf 2836)) (.node 3089 (.leaf 2984) (.leaf 3089))))) (.node 5639 (.node 4696 (.node 3719 (.node 3689 (.leaf 3164) (.leaf 3689)) (.node 4364 (.leaf 3719) (.leaf 4364))) (.node 5114 (.node 4739 (.leaf 4696) (.leaf 4739)) (.node 5354 (.leaf 5114) (.leaf 5354)))) (.node 6034 (.node 5906 (.node 5684 (.leaf 5639) (.leaf 5684)) (.node 5969 (.leaf 5906) (.leaf 5969))) (.node 7004 (.node 6179 (.leaf 6034) (.leaf 6179)) (.node 7274 (.leaf 7004) (.node 7379 (.leaf 7274) (.leaf 7379))))))) (.node 13859 (.node 10574 (.node 9974 (.node 9479 (.node 7544 (.leaf 7439) (.leaf 7544)) (.node 9731 (.leaf 9479) (.leaf 9731))) (.node 10229 (.node 10154 (.leaf 9974) (.leaf 10154)) (.node 10319 (.leaf 10229) (.leaf 10319)))) (.node 11939 (.node 10979 (.node 10709 (.leaf 10574) (.leaf 10709)) (.node 11279 (.leaf 10979) (.leaf 11279))) (.node 13289 (.node 12404 (.leaf 11939) (.leaf 12404)) (.node 13424 (.leaf 13289) (.node 13544 (.leaf 13424) (.leaf 13544)))))) (.node 16574 (.node 14759 (.node 14549 (.node 14009 (.leaf 13859) (.leaf 14009)) (.node 14684 (.leaf 14549) (.leaf 14684))) (.node 16394 (.node 15259 (.leaf 14759) (.leaf 15259)) (.node 16481 (.leaf 16394) (.leaf 16481)))) (.node 17354 (.node 17054 (.node 16696 (.leaf 16574) (.leaf 16696)) (.node 17344 (.leaf 17054) (.leaf 17344))) (.node 17444 (.node 17414 (.leaf 17354) (.leaf 17414)) (.node 17714 (.leaf 17444) (.node 17984 (.leaf 17714) (.leaf 17984)))))))) (.node 29234 (.node 23219 (.node 21149 (.node 19949 (.node 18974 (.node 18554 (.leaf 18046) (.leaf 18554)) (.node 19924 (.leaf 18974) (.leaf 19924))) (.node 20459 (.node 20309 (.leaf 19949) (.leaf 20309)) (.node 20639 (.leaf 20459) (.leaf 20639)))) (.node 22559 (.node 21514 (.node 21419 (.leaf 21149) (.leaf 21419)) (.node 21959 (.leaf 21514) (.leaf 21959))) (.node 22934 (.node 22766 (.leaf 22559) (.leaf 22766)) (.node 23054 (.leaf 22934) (.leaf 23054))))) (.node 26579 (.node 24809 (.node 23884 (.node 23879 (.leaf 23219) (.leaf 23879)) (.node 24014 (.leaf 23884) (.leaf 24014))) (.node 25664 (.node 25364 (.leaf 24809) (.leaf 25364)) (.node 25684 (.leaf 25664) (.leaf 25684)))) (.node 28664 (.node 27149 (.node 27089 (.leaf 26579) (.leaf 27089)) (.node 27719 (.leaf 27149) (.leaf 27719))) (.node 29024 (.node 28904 (.leaf 28664) (.leaf 28904)) (.node 29054 (.leaf 29024) (.node 29099 (.leaf 29054) (.leaf 29099))))))) (.node 35309 (.node 32599 (.node 29864 (.node 29519 (.node 29369 (.leaf 29234) (.leaf 29369)) (.node 29654 (.leaf 29519) (.leaf 29654))) (.node 31904 (.node 31601 (.leaf 29864) (.leaf 31601)) (.node 32534 (.leaf 31904) (.leaf 32534)))) (.node 34829 (.node 34594 (.node 33149 (.leaf 32599) (.leaf 33149)) (.node 34709 (.leaf 34594) (.leaf 34709))) (.node 34904 (.node 34889 (.leaf 34829) (.leaf 34889)) (.node 34966 (.leaf 34904) (.node 34994 (.leaf 34966) (.leaf 34994)))))) (.node 37814 (.node 36329 (.node 35969 (.node 35771 (.leaf 35309) (.leaf 35771)) (.node 36281 (.leaf 35969) (.leaf 36281))) (.node 37051 (.node 36644 (.leaf 36329) (.leaf 36644)) (.node 37181 (.leaf 37051) (.leaf 37181)))) (.node 39284 (.node 38314 (.node 37874 (.leaf 37814) (.leaf 37874)) (.node 38699 (.leaf 38314) (.leaf 38699))) (.node 40019 (.node 39899 (.leaf 39284) (.leaf 39899)) (.node 40484 (.leaf 40019) (.node 40619 (.leaf 40484) (.leaf 40619))))))))
private def t4 : Tree := .node 20323 (.node 7693 (.node 3418 (.node 1061 (.node 358 (.node 178 (.node 163 (.leaf 43) (.leaf 163)) (.node 328 (.leaf 178) (.leaf 328))) (.node 761 (.node 658 (.leaf 358) (.leaf 658)) (.node 853 (.leaf 761) (.leaf 853)))) (.node 2426 (.node 1318 (.node 1063 (.leaf 1061) (.leaf 1063)) (.node 1708 (.leaf 1318) (.leaf 1708))) (.node 2773 (.node 2638 (.leaf 2426) (.leaf 2638)) (.node 3131 (.leaf 2773) (.node 3238 (.leaf 3131) (.leaf 3238)))))) (.node 5113 (.node 3793 (.node 3643 (.node 3583 (.leaf 3418) (.leaf 3583)) (.node 3688 (.leaf 3643) (.leaf 3688))) (.node 4483 (.node 4481 (.leaf 3793) (.leaf 4481)) (.node 4616 (.leaf 4483) (.node 4813 (.leaf 4616) (.leaf 4813))))) (.node 6836 (.node 6478 (.node 5653 (.leaf 5113) (.leaf 5653)) (.node 6613 (.leaf 6478) (.leaf 6613))) (.node 7168 (.node 7166 (.leaf 6836) (.leaf 7166)) (.node 7288 (.leaf 7168) (.node 7588 (.leaf 7288) (.leaf 7588))))))) (.node 14578 (.node 11083 (.node 9628 (.node 7903 (.node 7751 (.leaf 7693) (.leaf 7751)) (.node 8818 (.leaf 7903) (.leaf 8818))) (.node 10453 (.node 10228 (.leaf 9628) (.leaf 10228)) (.node 10558 (.leaf 10453) (.node 10873 (.leaf 10558) (.leaf 10873))))) (.node 13228 (.node 11906 (.node 11098 (.leaf 11083) (.leaf 11098)) (.node 12163 (.leaf 11906) (.leaf 12163))) (.node 14083 (.node 13678 (.leaf 13228) (.leaf 13678)) (.node 14158 (.leaf 14083) (.node 14338 (.leaf 14158) (.leaf 14338)))))) (.node 17293 (.node 15388 (.node 14593 (.node 14591 (.leaf 14578) (.leaf 14591)) (.node 14681 (.leaf 14593) (.leaf 14681))) (.node 15583 (.node 15478 (.leaf 15388) (.leaf 15478)) (.node 15883 (.leaf 15583) (.node 16138 (.leaf 15883) (.leaf 16138))))) (.node 17938 (.node 17638 (.node 17561 (.leaf 17293) (.leaf 17561)) (.node 17713 (.leaf 17638) (.leaf 17713))) (.node 18508 (.node 18236 (.leaf 17938) (.leaf 18236)) (.node 19258 (.leaf 18508) (.node 19453 (.leaf 19258) (.leaf 19453)))))))) (.node 31168 (.node 25453 (.node 22273 (.node 20803 (.node 20458 (.node 20398 (.leaf 20323) (.leaf 20398)) (.node 20621 (.leaf 20458) (.leaf 20621))) (.node 21298 (.node 20908 (.leaf 20803) (.leaf 20908)) (.node 21401 (.leaf 21298) (.node 22168 (.leaf 21401) (.leaf 22168))))) (.node 23908 (.node 22783 (.node 22618 (.leaf 22273) (.leaf 22618)) (.node 23203 (.leaf 22783) (.leaf 23203))) (.node 24223 (.node 24161 (.leaf 23908) (.leaf 24161)) (.node 24326 (.leaf 24223) (.node 24328 (.leaf 24326) (.leaf 24328)))))) (.node 28423 (.node 26458 (.node 25813 (.node 25496 (.leaf 25453) (.leaf 25496)) (.node 25918 (.leaf 25813) (.leaf 25918))) (.node 27418 (.node 27086 (.leaf 26458) (.leaf 27086)) (.node 28168 (.leaf 27418) (.node 28318 (.leaf 28168) (.leaf 28318))))) (.node 29233 (.node 29158 (.node 28978 (.leaf 28423) (.leaf 28978)) (.node 29188 (.leaf 29158) (.leaf 29188))) (.node 30538 (.node 30103 (.leaf 29233) (.leaf 30103)) (.node 30958 (.leaf 30538) (.node 31003 (.leaf 30958) (.leaf 31003))))))) (.node 36928 (.node 34046 (.node 32878 (.node 31978 (.node 31513 (.leaf 31168) (.leaf 31513)) (.node 32278 (.leaf 31978) (.leaf 32278))) (.node 33283 (.node 33103 (.leaf 32878) (.leaf 33103)) (.node 33463 (.leaf 33283) (.node 33686 (.leaf 33463) (.leaf 33686))))) (.node 35128 (.node 34588 (.node 34421 (.leaf 34046) (.leaf 34421)) (.node 34993 (.leaf 34588) (.leaf 34993))) (.node 35876 (.node 35428 (.leaf 35128) (.leaf 35428)) (.node 35878 (.leaf 35876) (.node 36013 (.leaf 35878) (.leaf 36013)))))) (.node 39568 (.node 38516 (.node 38113 (.node 37018 (.leaf 36928) (.leaf 37018)) (.node 38383 (.leaf 38113) (.leaf 38383))) (.node 38966 (.node 38518 (.leaf 38516) (.leaf 38518)) (.node 39313 (.leaf 38966) (.node 39433 (.leaf 39313) (.leaf 39433))))) (.node 40331 (.node 40016 (.node 39913 (.leaf 39568) (.leaf 39913)) (.node 40093 (.leaf 40016) (.leaf 40093))) (.node 40543 (.node 40333 (.leaf 40331) (.leaf 40333)) (.node 40648 (.leaf 40543) (.node 40661 (.leaf 40648) (.leaf 40661))))))))
private def t5 : Tree := .node 19439 (.node 8639 (.node 2564 (.node 1139 (.node 119 (.node 29 (.leaf 14) (.node 59 (.leaf 29) (.leaf 59))) (.node 569 (.node 284 (.leaf 119) (.leaf 284)) (.node 614 (.leaf 569) (.leaf 614)))) (.node 1604 (.node 1214 (.leaf 1139) (.node 1229 (.leaf 1214) (.leaf 1229))) (.node 2279 (.node 2159 (.leaf 1604) (.leaf 2159)) (.node 2429 (.leaf 2279) (.leaf 2429))))) (.node 4859 (.node 4319 (.node 2939 (.leaf 2564) (.node 3209 (.leaf 2939) (.leaf 3209))) (.node 4559 (.node 4409 (.leaf 4319) (.leaf 4409)) (.node 4694 (.leaf 4559) (.leaf 4694)))) (.node 5879 (.node 5129 (.leaf 4859) (.node 5294 (.leaf 5129) (.leaf 5294))) (.node 7424 (.node 6419 (.leaf 5879) (.leaf 6419)) (.node 7934 (.leaf 7424) (.leaf 7934)))))) (.node 13694 (.node 10334 (.node 9719 (.node 8819 (.leaf 8639) (.node 9389 (.leaf 8819) (.leaf 9389))) (.node 10259 (.node 10034 (.leaf 9719) (.leaf 10034)) (.node 10319 (.leaf 10259) (.leaf 10319)))) (.node 12794 (.node 10589 (.leaf 10334) (.node 12704 (.leaf 10589) (.leaf 12704))) (.node 13304 (.node 12839 (.leaf 12794) (.leaf 12839)) (.node 13514 (.leaf 13304) (.leaf 13514))))) (.node 15974 (.node 14849 (.node 14024 (.leaf 13694) (.node 14294 (.leaf 14024) (.leaf 14294))) (.node 15434 (.node 15344 (.leaf 14849) (.leaf 15344)) (.node 15869 (.leaf 15434) (.leaf 15869)))) (.node 17279 (.node 16574 (.leaf 15974) (.node 16994 (.leaf 16574) (.leaf 16994))) (.node 17639 (.node 17354 (.leaf 17279) (.leaf 17354)) (.node 18779 (.leaf 17639) (.leaf 18779))))))) (.node 30689 (.node 26729 (.node 23024 (.node 20519 (.node 19754 (.leaf 19439) (.node 20069 (.leaf 19754) (.leaf 20069))) (.node 20984 (.node 20684 (.leaf 20519) (.leaf 20684)) (.node 21179 (.leaf 20984) (.leaf 21179)))) (.node 25394 (.node 24314 (.leaf 23024) (.node 24344 (.leaf 24314) (.leaf 24344))) (.node 25589 (.node 25544 (.leaf 25394) (.leaf 25544)) (.node 25679 (.leaf 25589) (.leaf 25679))))) (.node 28364 (.node 27224 (.node 27029 (.leaf 26729) (.node 27134 (.leaf 27029) (.leaf 27134))) (.node 27524 (.node 27389 (.leaf 27224) (.leaf 27389)) (.node 28049 (.leaf 27524) (.leaf 28049)))) (.node 29054 (.node 28664 (.leaf 28364) (.node 28874 (.leaf 28664) (.leaf 28874))) (.node 29804 (.node 29699 (.leaf 29054) (.leaf 29699)) (.node 30254 (.leaf 29804) (.leaf 30254)))))) (.node 35504 (.node 33944 (.node 31949 (.node 30794 (.leaf 30689) (.node 30869 (.leaf 30794) (.leaf 30869))) (.node 33074 (.node 32534 (.leaf 31949) (.leaf 32534)) (.node 33149 (.leaf 33074) (.leaf 33149)))) (.node 34559 (.node 33989 (.leaf 33944) (.node 34139 (.leaf 33989) (.leaf 34139))) (.node 34904 (.node 34709 (.leaf 34559) (.leaf 34709)) (.node 35279 (.leaf 34904) (.leaf 35279))))) (.node 38204 (.node 36644 (.node 35654 (.leaf 35504) (.node 35774 (.leaf 35654) (.leaf 35774))) (.node 36914 (.node 36899 (.leaf 36644) (.leaf 36899)) (.node 37559 (.leaf 36914) (.leaf 37559)))) (.node 38834 (.node 38264 (.leaf 38204) (.node 38699 (.leaf 38264) (.leaf 38699))) (.node 39509 (.node 38879 (.leaf 38834) (.leaf 38879)) (.node 39794 (.leaf 39509) (.leaf 39794)))))))
private def t6 : Tree := .node 25423 (.node 15326 (.node 7003 (.node 6686 (.leaf 2173) (.leaf 6686)) (.node 12266 (.leaf 7003) (.node 15013 (.leaf 12266) (.leaf 15013)))) (.node 16123 (.node 16063 (.leaf 15326) (.leaf 16063)) (.node 18911 (.leaf 16123) (.node 23141 (.leaf 18911) (.leaf 23141))))) (.node 34063 (.node 29021 (.node 28753 (.leaf 25423) (.leaf 28753)) (.node 32293 (.leaf 29021) (.node 33268 (.leaf 32293) (.leaf 33268)))) (.node 34948 (.node 34871 (.leaf 34063) (.leaf 34871)) (.node 35336 (.leaf 34948) (.node 36116 (.leaf 35336) (.leaf 36116)))))
private def t8 : Tree := .node 18614 (.node 9869 (.node 5834 (.node 3481 (.node 2069 (.node 1559 (.leaf 989) (.node 1979 (.leaf 1559) (.leaf 1979))) (.node 2516 (.leaf 2069) (.node 3119 (.leaf 2516) (.leaf 3119)))) (.node 4274 (.node 3959 (.leaf 3481) (.node 4139 (.leaf 3959) (.leaf 4139))) (.node 4934 (.node 4766 (.leaf 4274) (.leaf 4766)) (.node 5744 (.leaf 4934) (.leaf 5744))))) (.node 7349 (.node 6239 (.node 5891 (.leaf 5834) (.node 5924 (.leaf 5891) (.leaf 5924))) (.node 6979 (.node 6254 (.leaf 6239) (.leaf 6254)) (.node 7244 (.leaf 6979) (.leaf 7244)))) (.node 8279 (.node 7394 (.leaf 7349) (.node 7919 (.leaf 7394) (.leaf 7919))) (.node 8804 (.node 8549 (.leaf 8279) (.leaf 8549)) (.node 8864 (.leaf 8804) (.leaf 8864)))))) (.node 14701 (.node 12479 (.node 11624 (.node 11489 (.leaf 9869) (.node 11621 (.leaf 11489) (.leaf 11621))) (.node 12404 (.node 11669 (.leaf 11624) (.leaf 11669)) (.node 12431 (.leaf 12404) (.leaf 12431)))) (.node 13094 (.node 12509 (.leaf 12479) (.node 12721 (.leaf 12509) (.leaf 12721))) (.node 13934 (.node 13289 (.leaf 13094) (.leaf 13289)) (.node 14489 (.leaf 13934) (.leaf 14489))))) (.node 16196 (.node 15104 (.node 14714 (.leaf 14701) (.node 14984 (.leaf 14714) (.leaf 14984))) (.node 15394 (.node 15269 (.leaf 15104) (.leaf 15269)) (.node 15839 (.leaf 15394) (.leaf 15839)))) (.node 17609 (.node 16994 (.leaf 16196) (.node 17099 (.leaf 16994) (.leaf 17099))) (.node 18104 (.node 17729 (.leaf 17609) (.leaf 17729)) (.node 18574 (.leaf 18104) (.leaf 18574))))))) (.node 28759 (.node 24809 (.node 23249 (.node 22016 (.node 19574 (.leaf 18614) (.node 20894 (.leaf 19574) (.leaf 20894))) (.node 22514 (.leaf 22016) (.node 22844 (.leaf 22514) (.leaf 22844)))) (.node 23999 (.node 23339 (.leaf 23249) (.node 23929 (.leaf 23339) (.leaf 23929))) (.node 24611 (.node 24074 (.leaf 23999) (.leaf 24074)) (.node 24779 (.leaf 24611) (.leaf 24779))))) (.node 26831 (.node 25436 (.node 25019 (.leaf 24809) (.node 25381 (.leaf 25019) (.leaf 25381))) (.node 26189 (.node 25459 (.leaf 25436) (.leaf 25459)) (.node 26579 (.leaf 26189) (.leaf 26579)))) (.node 27344 (.node 26924 (.leaf 26831) (.node 27224 (.leaf 26924) (.leaf 27224))) (.node 27869 (.node 27734 (.leaf 27344) (.leaf 27734)) (.node 28066 (.leaf 27869) (.leaf 28066)))))) (.node 34049 (.node 30164 (.node 29044 (.node 28874 (.leaf 28759) (.node 28979 (.leaf 28874) (.leaf 28979))) (.node 29684 (.node 29429 (.leaf 29044) (.leaf 29429)) (.node 29969 (.leaf 29684) (.leaf 29969)))) (.node 31634 (.node 30824 (.leaf 30164) (.node 31411 (.leaf 30824) (.leaf 31411))) (.node 31861 (.node 31799 (.leaf 31634) (.leaf 31799)) (.node 33989 (.leaf 31861) (.leaf 33989))))) (.node 36209 (.node 35014 (.node 34244 (.leaf 34049) (.node 34754 (.leaf 34244) (.leaf 34754))) (.node 35459 (.node 35219 (.leaf 35014) (.leaf 35219)) (.node 36194 (.leaf 35459) (.leaf 36194)))) (.node 38474 (.node 37229 (.leaf 36209) (.node 37754 (.leaf 37229) (.leaf 37754))) (.node 39631 (.node 39614 (.leaf 38474) (.leaf 39614)) (.node 40184 (.leaf 39631) (.leaf 40184)))))))
private def t10 : Tree := .node 15454 (.node 5794 (.node 3134 (.node 2896 (.leaf 2551) (.leaf 2896)) (.node 4514 (.leaf 3134) (.leaf 4514))) (.node 9029 (.node 7726 (.leaf 5794) (.leaf 7726)) (.node 10024 (.leaf 9029) (.leaf 10024)))) (.node 27091 (.node 22634 (.node 18626 (.leaf 15454) (.leaf 18626)) (.node 23711 (.leaf 22634) (.leaf 23711))) (.node 39614 (.node 38386 (.leaf 27091) (.leaf 38386)) (.node 40184 (.leaf 39614) (.leaf 40184))))
private def t11 : Tree := .node 23888 (.node 6683 (.node 3863 (.leaf 1931) (.leaf 3863)) (.node 22538 (.leaf 6683) (.leaf 22538))) (.node 31646 (.node 28871 (.leaf 23888) (.leaf 28871)) (.node 32321 (.leaf 31646) (.leaf 32321)))
private def t12 : Tree := .node 18926 (.node 7586 (.node 2188 (.node 1856 (.leaf 1603) (.leaf 1856)) (.node 5036 (.leaf 2188) (.node 6836 (.leaf 5036) (.leaf 6836)))) (.node 14008 (.node 8486 (.leaf 7586) (.node 13678 (.leaf 8486) (.leaf 13678))) (.node 14426 (.leaf 14008) (.node 15146 (.leaf 14426) (.leaf 15146))))) (.node 33298 (.node 27373 (.node 20816 (.leaf 18926) (.node 21761 (.leaf 20816) (.leaf 21761))) (.node 28858 (.leaf 27373) (.node 30236 (.leaf 28858) (.leaf 30236)))) (.node 36688 (.node 33973 (.leaf 33298) (.node 34061 (.leaf 33973) (.leaf 34061))) (.node 37361 (.leaf 36688) (.node 40468 (.leaf 37361) (.leaf 40468)))))
private def t14 : Tree := .node 35833 (.node 20068 (.leaf 10033) (.node 24221 (.leaf 20068) (.leaf 24221))) (.node 38293 (.node 36416 (.leaf 35833) (.leaf 36416)) (.node 40138 (.leaf 38293) (.leaf 40138)))
private def t15 : Tree := .node 13379 (.node 10304 (.leaf 6689) (.node 12764 (.leaf 10304) (.leaf 12764))) (.node 25529 (.leaf 13379) (.node 26759 (.leaf 25529) (.leaf 26759)))
private def t16 : Tree := .node 19124 (.node 9539 (.node 5309 (.node 3869 (.node 1934 (.node 634 (.node 449 (.leaf 224) (.leaf 449)) (.node 899 (.leaf 634) (.leaf 899))) (.node 3001 (.node 2654 (.leaf 1934) (.leaf 2654)) (.node 3494 (.leaf 3001) (.leaf 3494)))) (.node 4574 (.node 4409 (.node 4304 (.leaf 3869) (.leaf 4304)) (.node 4456 (.leaf 4409) (.leaf 4456))) (.node 4669 (.node 4586 (.leaf 4574) (.leaf 4586)) (.node 4694 (.leaf 4669) (.leaf 4694))))) (.node 8609 (.node 6704 (.node 6404 (.node 6296 (.leaf 5309) (.leaf 6296)) (.node 6674 (.leaf 6404) (.leaf 6674))) (.node 6989 (.node 6839 (.leaf 6704) (.leaf 6839)) (.node 7739 (.leaf 6989) (.leaf 7739)))) (.node 9134 (.node 8819 (.node 8804 (.leaf 8609) (.leaf 8804)) (.node 8891 (.leaf 8819) (.leaf 8891))) (.node 9389 (.node 9149 (.leaf 9134) (.leaf 9149)) (.node 9421 (.leaf 9389) (.leaf 9421)))))) (.node 15854 (.node 13679 (.node 11534 (.node 10766 (.node 10619 (.leaf 9539) (.leaf 10619)) (.node 11354 (.leaf 10766) (.leaf 11354))) (.node 12809 (.node 11864 (.leaf 11534) (.leaf 11864)) (.node 13154 (.leaf 12809) (.leaf 13154)))) (.node 14954 (.node 13964 (.node 13834 (.leaf 13679) (.leaf 13834)) (.node 13979 (.leaf 13964) (.leaf 13979))) (.node 15479 (.node 15194 (.leaf 14954) (.leaf 15194)) (.node 15524 (.leaf 15479) (.leaf 15524))))) (.node 17909 (.node 16846 (.node 16699 (.node 16424 (.leaf 15854) (.leaf 16424)) (.node 16844 (.leaf 16699) (.leaf 16844))) (.node 17639 (.node 17609 (.leaf 16846) (.leaf 17609)) (.node 17759 (.leaf 17639) (.leaf 17759)))) (.node 18614 (.node 18299 (.node 18269 (.leaf 17909) (.leaf 18269)) (.node 18539 (.leaf 18299) (.leaf 18539))) (.node 18859 (.node 18779 (.leaf 18614) (.leaf 18779)) (.node 19079 (.leaf 18859) (.leaf 19079))))))) (.node 29804 (.node 24944 (.node 22124 (.node 20489 (.node 20126 (.node 20074 (.leaf 19124) (.leaf 20074)) (.node 20144 (.leaf 20126) (.leaf 20144))) (.node 21686 (.node 21344 (.leaf 20489) (.leaf 21344)) (.node 21704 (.leaf 21686) (.leaf 21704)))) (.node 23714 (.node 22664 (.node 22441 (.leaf 22124) (.leaf 22441)) (.node 22709 (.leaf 22664) (.leaf 22709))) (.node 23776 (.node 23729 (.leaf 23714) (.leaf 23729)) (.node 24779 (.leaf 23776) (.leaf 24779))))) (.node 27934 (.node 26309 (.node 26054 (.node 25601 (.leaf 24944) (.leaf 25601)) (.node 26186 (.leaf 26054) (.leaf 26186))) (.node 27076 (.node 26954 (.leaf 26309) (.leaf 26954)) (.node 27359 (.leaf 27076) (.leaf 27359)))) (.node 28799 (.node 28304 (.node 27974 (.leaf 27934) (.leaf 27974)) (.node 28331 (.leaf 28304) (.leaf 28331))) (.node 29684 (.node 29561 (.leaf 28799) (.leaf 29561)) (.node 29794 (.leaf 29684) (.leaf 29794)))))) (.node 35336 (.node 32444 (.node 31439 (.node 30449 (.node 30389 (.leaf 29804) (.leaf 30389)) (.node 31049 (.leaf 30449) (.leaf 31049))) (.node 32161 (.node 31709 (.leaf 31439) (.leaf 31709)) (.node 32234 (.leaf 32161) (.leaf 32234)))) (.node 34336 (.node 33404 (.node 32849 (.leaf 32444) (.leaf 32849)) (.node 33854 (.leaf 33404) (.leaf 33854))) (.node 35219 (.node 34654 (.leaf 34336) (.leaf 34654)) (.node 35279 (.leaf 35219) (.leaf 35279))))) (.node 37559 (.node 37079 (.node 36494 (.node 36206 (.leaf 35336) (.leaf 36206)) (.node 36599 (.leaf 36494) (.leaf 36599))) (.node 37229 (.node 37084 (.leaf 37079) (.leaf 37084)) (.node 37304 (.leaf 37229) (.leaf 37304)))) (.node 38624 (.node 37976 (.node 37709 (.leaf 37559) (.leaf 37709)) (.node 38164 (.leaf 37976) (.leaf 38164))) (.node 39451 (.node 39029 (.leaf 38624) (.leaf 39029)) (.node 40666 (.leaf 39451) (.leaf 40666)))))))
private def t18 : Tree := .node 23669 (.node 15044 (.node 5419 (.node 1889 (.leaf 944) (.node 2539 (.leaf 1889) (.leaf 2539))) (.node 11834 (.node 10424 (.leaf 5419) (.leaf 10424)) (.node 12794 (.leaf 11834) (.leaf 12794)))) (.node 20849 (.node 19424 (.node 18569 (.leaf 15044) (.leaf 18569)) (.node 20084 (.leaf 19424) (.leaf 20084))) (.node 23086 (.node 21646 (.leaf 20849) (.leaf 21646)) (.node 23449 (.leaf 23086) (.leaf 23449))))) (.node 32101 (.node 28096 (.node 26294 (.node 25589 (.leaf 23669) (.leaf 25589)) (.node 27899 (.leaf 26294) (.leaf 27899))) (.node 30064 (.node 28999 (.leaf 28096) (.leaf 28999)) (.node 30089 (.leaf 30064) (.leaf 30089)))) (.node 38849 (.node 34876 (.node 33524 (.leaf 32101) (.leaf 33524)) (.node 37139 (.leaf 34876) (.leaf 37139))) (.node 40519 (.node 40169 (.leaf 38849) (.leaf 40169)) (.node 40636 (.leaf 40519) (.leaf 40636)))))
private def t19 : Tree := .node 28976 (.node 15278 (.node 6458 (.leaf 2048) (.leaf 6458)) (.node 21401 (.leaf 15278) (.node 28016 (.leaf 21401) (.leaf 28016)))) (.node 36836 (.node 32918 (.leaf 28976) (.leaf 32918)) (.node 40598 (.leaf 36836) (.node 40676 (.leaf 40598) (.leaf 40676))))
private def t20 : Tree := .node 27538 (.node 14338 (.node 9793 (.node 7166 (.leaf 5068) (.leaf 7166)) (.node 12911 (.leaf 9793) (.node 13766 (.leaf 12911) (.leaf 13766)))) (.node 24281 (.node 15311 (.leaf 14338) (.node 17066 (.leaf 15311) (.leaf 17066))) (.node 24658 (.leaf 24281) (.node 25856 (.leaf 24658) (.leaf 25856))))) (.node 36581 (.node 34453 (.node 28693 (.leaf 27538) (.node 29006 (.leaf 28693) (.leaf 29006))) (.node 34721 (.leaf 34453) (.node 35306 (.leaf 34721) (.leaf 35306)))) (.node 39506 (.node 37438 (.leaf 36581) (.node 39088 (.leaf 37438) (.leaf 39088))) (.node 39913 (.leaf 39506) (.node 40331 (.leaf 39913) (.leaf 40331)))))
private def t22 : Tree := .node 10018 (.node 5008 (.leaf 2503) (.node 5591 (.leaf 5008) (.leaf 5591))) (.node 24566 (.node 21628 (.leaf 10018) (.leaf 21628)) (.node 33268 (.leaf 24566) (.leaf 33268)))
private def t23 : Tree := .node 28004 (.node 15254 (.leaf 8594) (.node 17189 (.leaf 15254) (.leaf 17189))) (.node 30509 (.leaf 28004) (.node 34379 (.leaf 30509) (.leaf 34379)))
private def t24 : Tree := .node 16184 (.node 7004 (.node 3449 (.node 2654 (.leaf 1724) (.node 2984 (.leaf 2654) (.leaf 2984))) (.node 5969 (.node 5309 (.leaf 3449) (.leaf 5309)) (.node 6899 (.leaf 5969) (.leaf 6899)))) (.node 12391 (.node 10619 (.node 7214 (.leaf 7004) (.leaf 7214)) (.node 11939 (.leaf 10619) (.leaf 11939))) (.node 14429 (.node 14009 (.leaf 12391) (.leaf 14009)) (.node 15284 (.leaf 14429) (.leaf 15284))))) (.node 28469 (.node 23879 (.node 21239 (.node 16964 (.leaf 16184) (.leaf 16964)) (.node 21704 (.leaf 21239) (.leaf 21704))) (.node 27109 (.node 23984 (.leaf 23879) (.leaf 23984)) (.node 28019 (.leaf 27109) (.leaf 28019)))) (.node 33931 (.node 32369 (.node 28859 (.leaf 28469) (.leaf 28859)) (.node 33929 (.leaf 32369) (.leaf 33929))) (.node 37634 (.node 34514 (.leaf 33931) (.leaf 34514)) (.node 39194 (.leaf 37634) (.leaf 39194)))))
private def t25 : Tree := .node 32036 (.node 23318 (.leaf 8243) (.leaf 23318)) (.node 36206 (.leaf 32036) (.leaf 36206))
private def t26 : Tree := .node 16394 (.node 7016 (.leaf 1126) (.leaf 7016)) (.node 39514 (.leaf 16394) (.leaf 39514))
private def t28 : Tree := .node 19796 (.node 19213 (.leaf 19211) (.leaf 19213)) (.node 29983 (.leaf 19796) (.leaf 29983))
private def t29 : Tree := .node 12809 (.leaf 6404) (.leaf 12809)
private def t30 : Tree := .node 22706 (.leaf 3493) (.leaf 22706)
private def t32 : Tree := .node 21119 (.node 9584 (.node 4754 (.node 2429 (.node 1214 (.node 1069 (.node 569 (.leaf 284) (.leaf 569)) (.node 1139 (.leaf 1069) (.leaf 1139))) (.node 1484 (.node 1409 (.leaf 1214) (.leaf 1409)) (.node 2324 (.leaf 1484) (.leaf 2324)))) (.node 2939 (.node 2786 (.node 2564 (.leaf 2429) (.leaf 2564)) (.node 2819 (.leaf 2786) (.leaf 2819))) (.node 4364 (.node 3221 (.leaf 2939) (.leaf 3221)) (.node 4409 (.leaf 4364) (.node 4649 (.leaf 4409) (.leaf 4649)))))) (.node 7789 (.node 5509 (.node 5129 (.node 4859 (.leaf 4754) (.leaf 4859)) (.node 5279 (.leaf 5129) (.leaf 5279))) (.node 5879 (.node 5639 (.leaf 5509) (.leaf 5639)) (.node 6284 (.leaf 5879) (.leaf 6284)))) (.node 8819 (.node 8414 (.node 7934 (.leaf 7789) (.leaf 7934)) (.node 8804 (.leaf 8414) (.leaf 8804))) (.node 9299 (.node 9164 (.leaf 8819) (.leaf 9164)) (.node 9371 (.leaf 9299) (.node 9524 (.leaf 9371) (.leaf 9524))))))) (.node 15326 (.node 11819 (.node 10319 (.node 9806 (.node 9719 (.leaf 9584) (.leaf 9719)) (.node 10259 (.leaf 9806) (.leaf 10259))) (.node 11279 (.node 10559 (.leaf 10319) (.leaf 10559)) (.node 11519 (.leaf 11279) (.leaf 11519)))) (.node 13711 (.node 12391 (.node 12101 (.leaf 11819) (.leaf 12101)) (.node 12569 (.leaf 12391) (.leaf 12569))) (.node 14294 (.node 14054 (.leaf 13711) (.leaf 14054)) (.node 14654 (.leaf 14294) (.node 15074 (.leaf 14654) (.leaf 15074)))))) (.node 19439 (.node 17551 (.node 15464 (.node 15434 (.leaf 15326) (.leaf 15434)) (.node 16829 (.leaf 15464) (.leaf 16829))) (.node 18329 (.node 17639 (.leaf 17551) (.leaf 17639)) (.node 19169 (.leaf 18329) (.node 19394 (.leaf 19169) (.leaf 19394))))) (.node 19814 (.node 19666 (.node 19544 (.leaf 19439) (.leaf 19544)) (.node 19754 (.leaf 19666) (.leaf 19754))) (.node 20959 (.node 20519 (.leaf 19814) (.leaf 20519)) (.node 20984 (.leaf 20959) (.node 21104 (.leaf 20984) (.leaf 21104)))))))) (.node 30869 (.node 25169 (.node 23519 (.node 22514 (.node 21811 (.node 21539 (.leaf 21119) (.leaf 21539)) (.node 22441 (.leaf 21811) (.leaf 22441))) (.node 22754 (.node 22559 (.leaf 22514) (.leaf 22559)) (.node 23269 (.leaf 22754) (.leaf 23269)))) (.node 24584 (.node 24344 (.node 23624 (.leaf 23519) (.leaf 23624)) (.node 24356 (.leaf 24344) (.leaf 24356))) (.node 24799 (.node 24779 (.leaf 24584) (.leaf 24779)) (.node 25106 (.leaf 24799) (.node 25139 (.leaf 25106) (.leaf 25139)))))) (.node 27914 (.node 27439 (.node 26426 (.node 25216 (.leaf 25169) (.leaf 25216)) (.node 26564 (.leaf 26426) (.leaf 26564))) (.node 27524 (.node 27499 (.leaf 27439) (.leaf 27499)) (.node 27704 (.leaf 27524) (.leaf 27704)))) (.node 29804 (.node 28109 (.node 28064 (.leaf 27914) (.leaf 28064)) (.node 29719 (.leaf 28109) (.leaf 29719))) (.node 30254 (.node 30149 (.leaf 29804) (.leaf 30149)) (.node 30284 (.leaf 30254) (.node 30794 (.leaf 30284) (.leaf 30794))))))) (.node 35504 (.node 33014 (.node 31634 (.node 30949 (.node 30929 (.leaf 30869) (.leaf 30929)) (.node 31094 (.leaf 30949) (.leaf 31094))) (.node 32189 (.node 31754 (.leaf 31634) (.leaf 31754)) (.node 32774 (.leaf 32189) (.leaf 32774)))) (.node 34094 (.node 33391 (.node 33049 (.leaf 33014) (.leaf 33049)) (.node 33659 (.leaf 33391) (.leaf 33659))) (.node 34334 (.node 34139 (.leaf 34094) (.leaf 34139)) (.node 34721 (.leaf 34334) (.node 35279 (.leaf 34721) (.leaf 35279)))))) (.node 38339 (.node 36254 (.node 35924 (.node 35774 (.leaf 35504) (.leaf 35774)) (.node 36194 (.leaf 35924) (.leaf 36194))) (.node 36884 (.node 36659 (.leaf 36254) (.leaf 36659)) (.node 37424 (.leaf 36884) (.node 38264 (.leaf 37424) (.leaf 38264))))) (.node 39089 (.node 38504 (.node 38474 (.leaf 38339) (.leaf 38474)) (.node 38879 (.leaf 38504) (.leaf 38879))) (.node 39614 (.node 39509 (.leaf 39089) (.leaf 39509)) (.node 39629 (.leaf 39614) (.node 40184 (.leaf 39629) (.leaf 40184))))))))
private def t34 : Tree := .node 24484 (.node 14909 (.node 7454 (.node 5716 (.leaf 1004) (.leaf 5716)) (.node 12241 (.leaf 7454) (.leaf 12241))) (.node 20879 (.node 16066 (.leaf 14909) (.leaf 16066)) (.node 24104 (.leaf 20879) (.leaf 24104)))) (.node 32174 (.node 29819 (.node 29681 (.leaf 24484) (.leaf 29681)) (.node 32134 (.leaf 29819) (.leaf 32134))) (.node 34106 (.node 32429 (.leaf 32174) (.leaf 32429)) (.node 36464 (.leaf 34106) (.node 38609 (.leaf 36464) (.leaf 38609)))))
private def t35 : Tree := .node 21746 (.node 7838 (.leaf 2738) (.leaf 7838)) (.node 24296 (.leaf 21746) (.leaf 24296))
private def t36 : Tree := .node 19736 (.node 5756 (.node 4781 (.node 2908 (.leaf 2188) (.leaf 2908)) (.node 5593 (.leaf 4781) (.leaf 5593))) (.node 9298 (.node 7796 (.leaf 5756) (.leaf 7796)) (.node 11203 (.leaf 9298) (.node 16888 (.leaf 11203) (.leaf 16888))))) (.node 31316 (.node 21943 (.node 20651 (.leaf 19736) (.leaf 20651)) (.node 23171 (.leaf 21943) (.node 25976 (.leaf 23171) (.leaf 25976)))) (.node 37586 (.node 34901 (.leaf 31316) (.leaf 34901)) (.node 39251 (.leaf 37586) (.node 39388 (.leaf 39251) (.leaf 39388)))))
private def t38 : Tree := .node 26953 (.node 22241 (.leaf 12656) (.leaf 22241)) (.node 33853 (.leaf 26953) (.leaf 33853))
private def t39 : Tree := .leaf 8984
private def t40 : Tree := .node 23234 (.node 5714 (.node 394 (.leaf 196) (.node 1676 (.leaf 394) (.leaf 1676))) (.node 11326 (.node 8614 (.leaf 5714) (.leaf 8614)) (.node 22654 (.leaf 11326) (.leaf 22654)))) (.node 31994 (.node 24166 (.leaf 23234) (.node 27914 (.leaf 24166) (.leaf 27914))) (.node 35656 (.node 34334 (.leaf 31994) (.leaf 34334)) (.node 39079 (.leaf 35656) (.leaf 39079))))
private def t41 : Tree := .node 19328 (.node 263 (.leaf 131) (.node 18638 (.leaf 263) (.leaf 18638))) (.node 34721 (.node 29696 (.leaf 19328) (.leaf 29696)) (.node 39638 (.leaf 34721) (.leaf 39638)))
private def t42 : Tree := .node 24494 (.node 13174 (.leaf 8234) (.node 16469 (.leaf 13174) (.leaf 16469))) (.node 32624 (.node 27431 (.leaf 24494) (.leaf 27431)) (.node 32881 (.leaf 32624) (.leaf 32881)))
private def t44 : Tree := .node 13228 (.node 7903 (.leaf 6613) (.node 12163 (.leaf 7903) (.leaf 12163))) (.node 24328 (.node 24326 (.leaf 13228) (.leaf 24326)) (.node 26458 (.leaf 24328) (.leaf 26458)))
private def t45 : Tree := .node 17639 (.node 8819 (.leaf 4409) (.leaf 8819)) (.node 29804 (.leaf 17639) (.node 35279 (.leaf 29804) (.leaf 35279)))
private def t46 : Tree := .node 14681 (.leaf 11833) (.leaf 14681)
private def t48 : Tree := .node 19574 (.node 10099 (.node 3364 (.node 1559 (.leaf 206) (.node 3119 (.leaf 1559) (.leaf 3119))) (.node 6239 (.node 3709 (.leaf 3364) (.leaf 3709)) (.node 8864 (.leaf 6239) (.leaf 8864)))) (.node 12886 (.node 12404 (.leaf 10099) (.node 12479 (.leaf 12404) (.leaf 12479))) (.node 16921 (.node 13289 (.leaf 12886) (.leaf 13289)) (.node 17729 (.leaf 16921) (.leaf 17729))))) (.node 33844 (.node 25436 (.node 19576 (.leaf 19574) (.node 24809 (.leaf 19576) (.leaf 24809))) (.node 30164 (.node 26579 (.leaf 25436) (.leaf 26579)) (.node 30649 (.leaf 30164) (.leaf 30649)))) (.node 39134 (.node 35459 (.leaf 33844) (.node 36046 (.leaf 35459) (.leaf 36046))) (.node 39944 (.node 39154 (.leaf 39134) (.leaf 39154)) (.node 40349 (.leaf 39944) (.leaf 40349)))))
private def t49 : Tree := .node 23801 (.node 8978 (.node 6848 (.leaf 2243) (.leaf 6848)) (.node 16058 (.leaf 8978) (.node 20318 (.leaf 16058) (.leaf 20318)))) (.node 28406 (.node 24866 (.leaf 23801) (.node 26636 (.leaf 24866) (.leaf 26636))) (.node 34478 (.leaf 28406) (.node 37616 (.leaf 34478) (.leaf 37616))))
private def t50 : Tree := .node 23401 (.node 10969 (.leaf 4376) (.node 11114 (.leaf 10969) (.leaf 11114))) (.node 33344 (.node 25934 (.leaf 23401) (.leaf 25934)) (.node 37049 (.leaf 33344) (.leaf 37049)))
private def t52 : Tree := .node 29728 (.node 18703 (.node 14863 (.leaf 12866) (.leaf 14863)) (.node 27373 (.leaf 18703) (.leaf 27373))) (.node 34063 (.node 34061 (.leaf 29728) (.leaf 34061)) (.node 37408 (.leaf 34063) (.leaf 37408)))
private def t53 : Tree := .node 26054 (.node 18539 (.leaf 11354) (.node 22709 (.leaf 18539) (.leaf 22709))) (.node 33404 (.leaf 26054) (.node 37079 (.leaf 33404) (.leaf 37079)))
private def t54 : Tree := .node 35833 (.leaf 17096) (.leaf 35833)
private def t56 : Tree := .node 22159 (.node 11071 (.leaf 9179) (.leaf 11071)) (.node 23786 (.leaf 22159) (.leaf 23786))
private def t58 : Tree := .leaf 8416
private def t59 : Tree := .node 38393 (.leaf 19196) (.leaf 38393)
private def t60 : Tree := .node 40738 (.leaf 20366) (.leaf 40738)
private def t62 : Tree := .leaf 40753
private def t63 : Tree := .leaf 40754
private def treeFn : ℕ → Tree
  | 1 => t1
  | 2 => t2
  | 4 => t4
  | 5 => t5
  | 6 => t6
  | 8 => t8
  | 10 => t10
  | 11 => t11
  | 12 => t12
  | 14 => t14
  | 15 => t15
  | 16 => t16
  | 18 => t18
  | 19 => t19
  | 20 => t20
  | 22 => t22
  | 23 => t23
  | 24 => t24
  | 25 => t25
  | 26 => t26
  | 28 => t28
  | 29 => t29
  | 30 => t30
  | 32 => t32
  | 34 => t34
  | 35 => t35
  | 36 => t36
  | 38 => t38
  | 39 => t39
  | 40 => t40
  | 41 => t41
  | 42 => t42
  | 44 => t44
  | 45 => t45
  | 46 => t46
  | 48 => t48
  | 49 => t49
  | 50 => t50
  | 52 => t52
  | 53 => t53
  | 54 => t54
  | 56 => t56
  | 58 => t58
  | 59 => t59
  | 60 => t60
  | 62 => t62
  | 63 => t63
  | _ => .nil
private theorem hinit : (treeFn 63).mem 40754 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c1 : closedMask 40755 liveFn spFn treeFn 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c2 : closedMask 40755 liveFn spFn treeFn 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c4 : closedMask 40755 liveFn spFn treeFn 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c5 : closedMask 40755 liveFn spFn treeFn 5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c6 : closedMask 40755 liveFn spFn treeFn 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c8 : closedMask 40755 liveFn spFn treeFn 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c10 : closedMask 40755 liveFn spFn treeFn 10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c11 : closedMask 40755 liveFn spFn treeFn 11 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c12 : closedMask 40755 liveFn spFn treeFn 12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c14 : closedMask 40755 liveFn spFn treeFn 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c15 : closedMask 40755 liveFn spFn treeFn 15 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c16 : closedMask 40755 liveFn spFn treeFn 16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c18 : closedMask 40755 liveFn spFn treeFn 18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c19 : closedMask 40755 liveFn spFn treeFn 19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c20 : closedMask 40755 liveFn spFn treeFn 20 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c22 : closedMask 40755 liveFn spFn treeFn 22 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c23 : closedMask 40755 liveFn spFn treeFn 23 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c24 : closedMask 40755 liveFn spFn treeFn 24 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c25 : closedMask 40755 liveFn spFn treeFn 25 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c26 : closedMask 40755 liveFn spFn treeFn 26 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c28 : closedMask 40755 liveFn spFn treeFn 28 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c29 : closedMask 40755 liveFn spFn treeFn 29 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c30 : closedMask 40755 liveFn spFn treeFn 30 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c32 : closedMask 40755 liveFn spFn treeFn 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c34 : closedMask 40755 liveFn spFn treeFn 34 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c35 : closedMask 40755 liveFn spFn treeFn 35 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c36 : closedMask 40755 liveFn spFn treeFn 36 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c38 : closedMask 40755 liveFn spFn treeFn 38 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c39 : closedMask 40755 liveFn spFn treeFn 39 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c40 : closedMask 40755 liveFn spFn treeFn 40 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c41 : closedMask 40755 liveFn spFn treeFn 41 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c42 : closedMask 40755 liveFn spFn treeFn 42 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c44 : closedMask 40755 liveFn spFn treeFn 44 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c45 : closedMask 40755 liveFn spFn treeFn 45 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c46 : closedMask 40755 liveFn spFn treeFn 46 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c48 : closedMask 40755 liveFn spFn treeFn 48 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c49 : closedMask 40755 liveFn spFn treeFn 49 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c50 : closedMask 40755 liveFn spFn treeFn 50 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c52 : closedMask 40755 liveFn spFn treeFn 52 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c53 : closedMask 40755 liveFn spFn treeFn 53 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c54 : closedMask 40755 liveFn spFn treeFn 54 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c56 : closedMask 40755 liveFn spFn treeFn 56 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c58 : closedMask 40755 liveFn spFn treeFn 58 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c59 : closedMask 40755 liveFn spFn treeFn 59 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c60 : closedMask 40755 liveFn spFn treeFn 60 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c62 : closedMask 40755 liveFn spFn treeFn 62 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem c63 : closedMask 40755 liveFn spFn treeFn 63 = true := by decide +kernel
private theorem hclosed : ∀ m, 1 ≤ m → m < 64 → closedMask 40755 liveFn spFn treeFn m = true := by
  intro m hm1 hm64
  interval_cases m
  · exact c1
  · exact c2
  · rfl
  · exact c4
  · exact c5
  · exact c6
  · rfl
  · exact c8
  · rfl
  · exact c10
  · exact c11
  · exact c12
  · rfl
  · exact c14
  · exact c15
  · exact c16
  · rfl
  · exact c18
  · exact c19
  · exact c20
  · rfl
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · rfl
  · exact c28
  · exact c29
  · exact c30
  · rfl
  · exact c32
  · rfl
  · exact c34
  · exact c35
  · exact c36
  · rfl
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · rfl
  · exact c44
  · exact c45
  · exact c46
  · rfl
  · exact c48
  · exact c49
  · exact c50
  · rfl
  · exact c52
  · exact c53
  · exact c54
  · rfl
  · exact c56
  · rfl
  · exact c58
  · exact c59
  · exact c60
  · rfl
  · exact c62
  · exact c63
private theorem hbase : ∀ x, x % 3 = 2 → x % 5 = 4 → x % 11 = 10 → x % 13 = 12 → x % 19 = 18 → x % 40755 = 40754 := by
  intro x h3 h5 h11 h13 h19
  have d3 : 3 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h3
  have d5 : 5 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h5
  have d11 : 11 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h11
  have d13 : 13 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h13
  have d19 : 19 ∣ x + 1 := dvd_succ_of_mod_eq_pred (by decide) h19
  have d15 : 15 ∣ x + 1 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd d3 d5
  have d165 : 165 ∣ x + 1 := (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd d15 d11
  have d2145 : 2145 ∣ x + 1 := (by decide : Nat.Coprime 165 13).mul_dvd_of_dvd_of_dvd d165 d13
  have d40755 : 40755 ∣ x + 1 := (by decide : Nat.Coprime 2145 19).mul_dvd_of_dvd_of_dvd d2145 d19
  exact mod_eq_pred_of_dvd_succ (by decide) d40755
theorem solve {n : ℕ} (hs : Squarefree n) (hcard : n.primeFactors.card = 355) : OeisA245211.a n ≠ n :=
  walk_impossible (by decide) ps rfl hprod hcert 40755 (by decide) (by decide) (by decide)
    liveFn (by intro x ⟨h3, h5, h11, h13, h19⟩; simp only [liveFn, Bool.and_eq_true, decide_eq_true_eq]; rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 40755)]; rw [Nat.mod_mod_of_dvd x (by decide : 5 ∣ 40755)]; rw [Nat.mod_mod_of_dvd x (by decide : 11 ∣ 40755)]; rw [Nat.mod_mod_of_dvd x (by decide : 13 ∣ 40755)]; rw [Nat.mod_mod_of_dvd x (by decide : 19 ∣ 40755)]; simp_all)
    spFn hsp treeFn hinit hbase hclosed hs hcard
end Case355

end Counts265to355

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n _ hs hcard
  rcases hcard with h | h | h | h | h
  · exact Counts265to355.Case265.solve hs h
  · exact Counts265to355.Case299.solve hs h
  · exact Counts265to355.Case305.solve hs h
  · exact Counts265to355.Case335.solve hs h
  · exact Counts265to355.Case355.solve hs h
