import OMAReductions.R_oeis_a085053_R1
import Mathlib

/-!
# A085053 above 1000 via parity of Dirichlet characters

At the cutoff n² the principal character contributes at least 2n²/3.
Under the two one-sided estimates below the total is at least n²/3.
Orthogonality projects onto the class 1 with multiplicity φ(n).

In the class 1, a prime base occurs with at most one positive exponent. The
squares cost at most (4/5)n√n log n after multiplication by φ(n).
All higher powers together cost at most n log(4) times the cube root
of n². For n > 1000 this leaves positive mass on actual primes.

The two hypotheses ask for lower bounds on the sums over the even and
odd nonprincipal characters. No pointwise estimate for individual characters
is assumed.
-/

-- Reduction of oeis-a085053.R1.H2
-- Credit: @Cube-Oakley

namespace OMA.R_oeis_a085053_R1_H2_R2

open Finset ArithmeticFunction
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b777c5ce0838cdbe8c3adbb0b8e8794851efb2bb/proofs/OeisA34693.exists_k.R2.H2.lean (via LTS Wiki)
private lemma roots_mul_le (e m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    Nat.card (rootsOfUnity e (ZMod (m * n))) ≤ Nat.card (rootsOfUnity e (ZMod m)) * Nat.card (rootsOfUnity e (ZMod n)) := by
  let E := ZMod.chineseRemainder h
  let f := RingHom.fst (ZMod m) (ZMod n) |>.comp E.toRingHom
  let g := RingHom.snd (ZMod m) (ZMod n) |>.comp E.toRingHom
  rw [← Nat.card_prod]
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  exact Nat.card_le_card_of_injective
    (fun x ↦ (restrictRootsOfUnity f e x, restrictRootsOfUnity g e x)) (by
      intro x y hxy
      apply rootsOfUnity.coe_injective
      apply E.injective
      exact Prod.ext
        (congrArg (fun a : rootsOfUnity e (ZMod m) × _ ↦ a.1.val.val) hxy)
        (congrArg (fun a : _ × rootsOfUnity e (ZMod n) ↦ a.2.val.val) hxy))

private lemma roots_eq_gcd (e n : ℕ) [NeZero n] [IsCyclic (ZMod n)ˣ] :
    Nat.card (rootsOfUnity e (ZMod n)) = (Nat.totient n).gcd e := by
  rw [rootsOfUnity_eq_ker, IsCyclic.card_powMonoidHom_ker,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private lemma roots_le_totient (e n : ℕ) [NeZero n] : Nat.card (rootsOfUnity e (ZMod n)) ≤ n.totient := by
  rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

private lemma square_two_pow (k : ℕ) : Nat.card (rootsOfUnity 2 (ZMod (2 ^ (k + 3)))) ≤ 4 := by
  let : NeZero (2 ^ (k + 3)) := ⟨by positivity⟩
  let G := (ZMod (2 ^ (k + 3)))ˣ
  have hu : IsUnit (5 : ZMod (2 ^ (k + 3))) := by
    rw [show (5 : ZMod (2 ^ (k + 3))) = ((5 : ℕ) : ZMod (2 ^ (k + 3))) by norm_num,
      ZMod.isUnit_iff_coprime]
    exact (by decide : Nat.Coprime 5 2).pow_right _
  let u : G := hu.unit
  have ho : orderOf u = 2 ^ (k + 1) := by
    rw [← orderOf_injective _ Units.coeHom_injective u]
    change orderOf (↑hu.unit : ZMod (2 ^ (k + 3))) = _
    rw [IsUnit.unit_spec]
    exact ZMod.orderOf_five (k + 1)
  let f : G →* G := powMonoidHom 2
  have hmem : u ^ 2 ∈ f.range := ⟨u, rfl⟩
  let v : f.range := ⟨u ^ 2, hmem⟩
  have hv : orderOf v = 2 ^ k := by
    rw [← orderOf_injective f.range.subtype Subtype.val_injective v]
    change orderOf (u ^ 2) = _
    rw [orderOf_pow, ho, Nat.gcd_eq_right (dvd_pow_self _ (by omega)), pow_succ]
    simp
  have hr : 2 ^ k ≤ Nat.card f.range :=
    Nat.le_of_dvd (Nat.card_pos (α := f.range)) (hv ▸ orderOf_dvd_natCard v)
  have hc := f.ker.card_mul_index
  rw [Subgroup.index_ker, Nat.card_eq_fintype_card (α := G)] at hc
  have htot : Fintype.card G = 4 * 2 ^ k := by
    change Fintype.card (ZMod (2 ^ (k + 3)))ˣ = _
    rw [ZMod.card_units_eq_totient, show k + 3 = (k + 2) + 1 by omega,
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp [pow_add, mul_comm]
  rw [htot] at hc
  rw [rootsOfUnity_eq_ker]
  change Nat.card f.ker ≤ 4
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hr).trans hc.le) (by positivity)

private lemma residueRoots_le (e n : ℕ) [NeZero e] [NeZero n] :
    (((range n).filter fun p => p^e ≡ 1 [MOD n])).card ≤ Nat.card (rootsOfUnity e (ZMod n)) := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  let f (p : ((range n).filter fun p => p^e ≡ 1 [MOD n])) : rootsOfUnity e (ZMod n) :=
    rootsOfUnity.mkOfPowEq (p.val : ZMod n) (by
      simpa using (ZMod.natCast_eq_natCast_iff (p.val ^ e) 1 n).mpr
        (Finset.mem_filter.mp p.prop).2)
  apply Nat.card_le_card_of_injective f
  intro p q he
  apply Subtype.ext
  have hp := Finset.mem_range.mp (Finset.mem_filter.mp p.prop).1
  have hq := Finset.mem_range.mp (Finset.mem_filter.mp q.prop).1
  simpa [f, ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] using
    congrArg (fun x : rootsOfUnity e (ZMod n) ↦ x.val.val.val) he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b777c5ce0838cdbe8c3adbb0b8e8794851efb2bb/reductions/OeisA34693.exists_k.R2.lean (via LTS Wiki)
theorem single_power_base_below_square {n p e f : ℕ} (hn : 1 < n) (hp : 1 < p)
    (he : 0 < e) (hef : e < f) (heq : p^e ≡ 1 [MOD n]) (hfq : p^f ≡ 1 [MOD n]) :
    n^2 < p^f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hef.le
  have hd : 0 < d := by omega
  have hpd : p^d ≡ 1 [MOD n] := by
    simpa [pow_add] using (((heq.mul_right (p^d)).symm).trans (pow_add p e d ▸ hfq))
  have hlow (i : ℕ) (hi : 0 < i) (h : p^i ≡ 1 [MOD n]) : n < p^i := by
    have hp1 := Nat.one_lt_pow (by omega : i ≠ 0) hp
    by_contra! hs
    by_cases hlt : p^i < n
    · have := Nat.mod_eq_of_lt hlt
      change p^i % n = 1 % n at h
      rw [this, Nat.mod_eq_of_lt hn] at h
      omega
    · have hx : p^i = n := by omega
      change p^i % n = 1 % n at h
      simp [hx, Nat.mod_eq_of_lt hn] at h
  simpa [pow_two, pow_add] using Nat.mul_lt_mul'' (hlow e he heq) (hlow d hd hpd)

private lemma local_weight (p : ℕ) (hp : p.Prime) :
    25 * ((p-1) * 2)^2 ≤ 16 * p^3 := by
  have b := hp.two_le
  by_cases h : 7 ≤ p
  · calc
      _ ≤ 25 * (p * 2)^2 := by gcongr; omega
      _ = 100 * p^2 := by ring
      _ ≤ 16 * p * p^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · interval_cases p <;> decide

private lemma weight_prime_power (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    25 * ((p^k).totient * Nat.card (rootsOfUnity 2 (ZMod (p^k))))^2 ≤ 16 * (p^k)^3 := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases h : p = 2
  · subst p
    rcases k with _ | _ | _ | k
    · omega
    · have h := roots_le_totient 2 (2^1)
      have b : (2^1).totient = 1 := by decide
      exact (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 2)).trans
        (by rw [b]; decide)
    · have h := roots_le_totient 2 (2^2)
      have b : (2^2).totient = 2 := by decide
      exact (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 2)).trans
        (by rw [b]; decide)
    · have hh : 8 ≤ 2^(k+3) := by
        simpa using (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ k + 3 by omega))
      have hu : (2^(k+3)).totient * 4 = 2 * 2^(k+3) := by
        rw [Nat.totient_prime_pow_succ Nat.prime_two (k+2)]
        ring
      calc
        _ ≤ 25 * ((2^(k+3)).totient * 4)^2 :=
          Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (square_two_pow k)) 2)
        _ = 100 * (2^(k+3))^2 := by rw [hu]; ring
        _ ≤ 16 * (2^(k+3)) * (2^(k+3))^2 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
  · let := ZMod.isCyclic_units_of_prime_pow p hp h k
    have small : Nat.card (rootsOfUnity 2 (ZMod (p^k))) ≤ 2 := by
      rw [roots_eq_gcd]
      exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right ..)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ hp k]
    calc
      _ ≤ 25 * (p^k * (p-1) * 2)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ small) 2)
      _ = 25 * ((p-1)*2)^2 * (p^k)^2 := by ring
      _ ≤ 16 * p^3 * (p^k)^2 := Nat.mul_le_mul_right _ (local_weight p hp)
      _ ≤ 16 * p^3 * (p^k)^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pow_pos hp.pos _) (by decide))
      _ = _ := by rw [pow_succ p k]; ring

/-- Each prime-power factor contributes at most 4/5 of its
three-halves power after weighting its square roots by the totient. -/
lemma square_weight (n : ℕ) (hn : 1 < n) :
    25 * (n.totient * Nat.card (rootsOfUnity 2 (ZMod n)))^2 ≤ 16 * n^3 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p k hp hk => exact weight_prime_power p k hp hk
  | coprime a b ha hb co ia ib =>
    have ra := roots_mul_le 2 a b (by omega) (by omega) co
    have la := ia ha
    have lb : (b.totient * Nat.card (rootsOfUnity 2 (ZMod b)))^2 ≤ b^3 := by
      have := ib hb
      omega
    rw [Nat.totient_mul co]
    calc
      _ ≤ 25 * (a.totient * b.totient * (Nat.card (rootsOfUnity 2 (ZMod a)) *
          Nat.card (rootsOfUnity 2 (ZMod b))))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ra) 2)
      _ = 25 * (a.totient * Nat.card (rootsOfUnity 2 (ZMod a)))^2 *
          (b.totient * Nat.card (rootsOfUnity 2 (ZMod b)))^2 := by ring
      _ ≤ 16 * a^3 * b^3 := Nat.mul_le_mul la lb
      _ = _ := by ring
/-- On one prime base all supported terms divide the largest.
The divisor sum of the von Mangoldt function bounds their weight. -/
private lemma one_base (S : Finset ℕ) (X p : ℕ) (hX : 1 ≤ X)
    (hs : ∀ m ∈ S, m ≤ X ∧ IsPrimePow m ∧ m.minFac = p) :
    (∑ m ∈ S, vonMangoldt m) ≤ Real.log X := by
  have data (m : ℕ) (hm : m ∈ S) : p.Prime ∧ ∃ e : ℕ, p^e = m := by
    obtain ⟨_,hpow,hp⟩ := hs m hm
    obtain ⟨q,e,hq,he,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    rw [hq.pow_minFac he.ne'] at hp
    subst p
    exact ⟨hq,e,rfl⟩
  by_cases h : S.Nonempty
  · let a := S.max' h
    have ha : a ∈ S := S.max'_mem h
    obtain ⟨hp,e,he⟩ := data a ha
    have sub : S ⊆ a.divisors := by
      intro m hm
      obtain ⟨_,f,hf⟩ := data m hm
      have le : p^f ≤ p^e := by rw [hf,he]; exact S.le_max' _ hm
      rw [Nat.mem_divisors, ← he, ← hf]
      exact ⟨Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp le),
        pow_ne_zero _ hp.ne_zero⟩
    calc
      _ ≤ ∑ m ∈ a.divisors, vonMangoldt m :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
      _ = Real.log a := vonMangoldt_sum
      _ ≤ Real.log X := Real.log_le_log
        (by rw [← he]; exact_mod_cast pow_pos hp.pos e) (by exact_mod_cast (hs a ha).1)
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    exact Real.log_nonneg (by exact_mod_cast hX)

private lemma ramification (n X : ℕ) (hn : 0 < n) (hX : 1 ≤ X) :
    (∑ m ∈ Icc 1 X with ¬ m.Coprime n, vonMangoldt m) ≤ (n:ℝ) * Real.log X := by
  let T := (Icc 1 X).filter (fun m => ¬ m.Coprime n)
  let S := T.filter IsPrimePow
  have hS (m : ℕ) (hm : m ∈ S) : m ≤ X ∧ IsPrimePow m ∧ m.minFac ∈ Icc 1 n := by
    obtain ⟨ht,pp⟩ := mem_filter.mp hm
    obtain ⟨hl,nc⟩ := mem_filter.mp ht
    refine ⟨(mem_Icc.mp hl).2,pp,?_⟩
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp pp
    rw [hp.pow_minFac he.ne']
    have dvd : p ∣ n := by
      by_contra h
      exact nc ((hp.coprime_iff_not_dvd.mpr h).pow_left _)
    exact mem_Icc.mpr ⟨hp.pos,Nat.le_of_dvd hn dvd⟩
  have mapt (m : ℕ) (hm : m ∈ S) : m.minFac ∈ Icc 1 n := (hS m hm).2.2
  calc
    _ = ∑ m ∈ S, vonMangoldt m := by
      symm
      refine sum_subset (filter_subset IsPrimePow T) ?_
      exact fun m hm h => vonMangoldt_eq_zero_iff.mpr
        (fun pp => h (mem_filter.mpr ⟨hm,pp⟩))
    _ = ∑ p ∈ Icc 1 n, ∑ m ∈ S with m.minFac = p, vonMangoldt m :=
      (sum_fiberwise_of_maps_to (g := Nat.minFac) mapt vonMangoldt).symm
    _ ≤ ∑ _p ∈ Icc 1 n, Real.log X := by
      refine sum_le_sum fun p _ => one_base _ _ p hX ?_
      intro m h
      obtain ⟨hm,he⟩ := mem_filter.mp h
      exact ⟨(hS m hm).1,(hS m hm).2.1,he⟩
    _ = _ := by simp
private lemma log_estimate {x : ℝ} (hx : 1000 < x) :
    Real.log x ≤ 2 / 9 * Real.sqrt x ∧ Real.log x ≤ x / 135 := by
  have pos : 0 < x := by linarith
  have low : 63 / 2 ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num) pos.le).mpr (by linarith)
  have sq := Real.sq_sqrt pos.le
  have scale := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / (2:ℝ)^5 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt pos.le,Real.log_pow] at scale
  have a : Real.log x ≤ 2 / 9 * Real.sqrt x := by
    norm_num at scale
    linarith [Real.log_two_lt_d9]
  refine ⟨a,?_⟩
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt x - 30 by linarith) (Real.sqrt_nonneg x)]

lemma principal_mass (n : ℕ) (hn : 1000 < n) :
    (n:ℝ)^2 * (2/3) ≤ ∑ m ∈ Icc 1 (n^2) with m.Coprime n, vonMangoldt m := by
  have large : (1000:ℝ) < n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have lg := (log_estimate large).2
  have hpsi := Chebyshev.psi_ge (n^2)
  have id : Chebyshev.psi ↑(n^2 : ℕ) = ∑ m ∈ Icc 1 (n^2), vonMangoldt m := by
    rw [Chebyshev.psi,Nat.floor_natCast]
    congr 1
  rw [id, ← sum_filter_add_sum_filter_not _ (fun m => m.Coprime n)] at hpsi
  have hr := ramification n (n^2) (by omega) (by nlinarith)
  push_cast at hr hpsi
  rw [Real.log_pow] at hr
  have top : Real.log ((n:ℝ)^2+1) ≤ 3 * Real.log n := by
    have h : (n:ℝ)^2+1 ≤ (n:ℝ)^3 := by
      nlinarith [mul_le_mul_of_nonneg_right large.le (sq_nonneg (n:ℝ))]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) h
  norm_num at hr
  nlinarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left lg pos.le]
set_option maxHeartbeats 800000 in
/-- The cutoff n² allows just one prime power per base in the class 1.
A square has a quadratic root for its base. Higher powers are charged
once to their prime base in the range up to the cube root. -/
lemma proper_powers (n : ℕ) (hn : 1 < n) :
    (∑ m ∈ Icc 1 (n^2) with m ≡ 1 [MOD n] ∧ ¬ m.Prime, vonMangoldt m) ≤
      (Nat.card (rootsOfUnity 2 (ZMod n)) : ℝ) * Real.log n +
      Real.log 4 * (Nat.nthRoot 3 (n^2) : ℝ) := by
  let : NeZero n := ⟨by omega⟩
  let T := (Icc 1 (n^2)).filter (fun m => m ≡ 1 [MOD n] ∧ ¬ m.Prime)
  let S := T.filter IsPrimePow
  let B := S.image Nat.minFac
  let D := (range n).filter (fun p => p^2 ≡ 1 [MOD n])
  let P := (Nat.nthRoot 3 (n^2)).primesLE
  have data (m : ℕ) (hm : m ∈ S) :
      m.minFac.Prime ∧ ∃ e : ℕ, 2 ≤ e ∧ m.minFac^e = m ∧ m ≤ n^2 ∧ m ≡ 1 [MOD n] := by
    obtain ⟨ht,pp⟩ := mem_filter.mp hm
    obtain ⟨hl,modu,np⟩ := mem_filter.mp ht
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp pp
    rw [hp.pow_minFac he.ne']
    refine ⟨hp,e,?_,rfl,(mem_Icc.mp hl).2,modu⟩
    by_contra! small
    obtain rfl : e = 1 := by omega
    exact np (by simpa)
  have inject : Set.InjOn Nat.minFac (↑S : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨hp,e,he,pe,lx,rx⟩ := data x hx
    obtain ⟨_,f,hf,pf,ly,ry⟩ := data y hy
    change x.minFac = y.minFac at eq
    rw [← eq] at pf
    rw [← pe] at lx rx
    rw [← pf] at ly ry
    rcases lt_trichotomy e f with lt|rfl|gt
    · exact (ly.not_gt (single_power_base_below_square hn hp.one_lt (by omega) lt rx ry)).elim
    · exact pe.symm.trans pf
    · exact (lx.not_gt (single_power_base_below_square hn hp.one_lt (by omega) gt ry rx)).elim
  have sub : B ⊆ D ∪ P := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨pr,e,he,pe,lm,rm⟩ := data m hm
    rcases he.eq_or_lt with h|h
    · subst e
      rw [← pe] at lm rm
      refine mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr ?_,rm⟩)
      have le := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp lm
      refine lt_of_le_of_ne le ?_
      intro eq
      change m.minFac^2 % n = 1 % n at rm
      simp [eq,pow_two,Nat.mod_eq_of_lt hn] at rm
    · refine mem_union_right _ (Nat.mem_primesLE.mpr ⟨(Nat.le_nthRoot_iff (by decide)).mpr ?_,pr⟩)
      exact (Nat.pow_le_pow_right pr.pos h).trans (pe.le.trans lm)
  have nn (p : ℕ) : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  calc
    _ = ∑ m ∈ S, vonMangoldt m := by
      symm
      refine sum_subset (filter_subset IsPrimePow T) ?_
      exact fun m hm h => vonMangoldt_eq_zero_iff.mpr
        (fun pp => h (mem_filter.mpr ⟨hm,pp⟩))
    _ = ∑ p ∈ B, Real.log p := by
      unfold B
      rw [sum_image inject]
      refine sum_congr rfl fun m hm => ?_
      rw [vonMangoldt_apply,if_pos (mem_filter.mp hm).2]
    _ ≤ ∑ p ∈ D ∪ P, Real.log p :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => nn p)
    _ ≤ (∑ p ∈ D, Real.log p) + ∑ p ∈ P, Real.log p := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun p _ => nn p)
    _ ≤ _ := by
      refine add_le_add ?_ ?_
      · calc
          _ ≤ ∑ _p ∈ D, Real.log n := by
            refine sum_le_sum fun p hp => ?_
            have le := mem_range.mp (mem_filter.mp hp).1
            by_cases h : p = 0
            · simpa [h] using nn n
            exact Real.log_le_log (by positivity) (by exact_mod_cast le.le)
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast residueRoots_le 2 n) (nn n)
      · unfold P
        rw [← Chebyshev.theta_eq_sum_primesLE_log]
        exact Chebyshev.theta_le_log4_mul_x (by positivity)
private lemma mass_estimate (n : ℕ) (hn : 1000 < n) :
    (n.totient:ℝ) *
        (Nat.card (rootsOfUnity 2 (ZMod n)) * Real.log n +
          Real.log 4 * (Nat.nthRoot 3 (n^2) : ℝ)) < (n:ℝ)^2 / 3 := by
  have hx : (1000:ℝ) < n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have wc : (n.totient:ℝ) * Nat.card (rootsOfUnity 2 (ZMod n)) ≤
      4/5 * (n:ℝ) * Real.sqrt n := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    have h : 25 * ((n.totient:ℝ) * Nat.card (rootsOfUnity 2 (ZMod n)))^2 ≤
        16 * (n:ℝ)^3 := by exact_mod_cast square_weight n (by omega)
    rw [mul_pow (4 / 5 * (n:ℝ)),Real.sq_sqrt pos.le]
    linarith
  have lo : (Nat.nthRoot 3 (n^2) : ℝ) ≤ (n:ℝ) / 10 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    have le : (Nat.nthRoot 3 (n^2) : ℝ)^3 ≤ (n:ℝ)^2 := by
      exact_mod_cast Nat.pow_nthRoot_le (a:=n^2) (n:=3) (Or.inl (by decide))
    exact le.trans (by nlinarith [mul_le_mul_of_nonneg_right hx.le (sq_nonneg (n:ℝ))])
  have small : Real.log 4 ≤ 7/5 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  rw [mul_add,← mul_assoc]
  calc
    _ ≤ (4/5 * (n:ℝ) * Real.sqrt n) * (2/9 * Real.sqrt n) +
        (n:ℝ) * (7/5 * ((n:ℝ)/10)) := by
      exact add_le_add
        (mul_le_mul wc (log_estimate hx).1 (Real.log_natCast_nonneg n) (by positivity))
        (mul_le_mul (by exact_mod_cast Nat.totient_le n)
          (mul_le_mul small lo (by positivity) (by norm_num)) (by positivity) pos.le)
    _ = (143/450:ℝ) * (n:ℝ)^2 := by
      rw [mul_mul_mul_comm (4/5 * (n:ℝ)) (Real.sqrt n), Real.mul_self_sqrt pos.le]
      ring
    _ < _ := by nlinarith [sq_pos_of_pos pos]

lemma proper_mass (n : ℕ) (hn : 1000 < n) :
    (n.totient:ℝ) * (∑ m ∈ Icc 1 (n^2) with m ≡ 1 [MOD n] ∧ ¬ m.Prime, vonMangoldt m)
      < (n:ℝ)^2 / 3 :=
  (mul_le_mul_of_nonneg_left (proper_powers n (by omega)) (Nat.cast_nonneg n.totient)).trans_lt
    (mass_estimate n hn)
lemma orthogonality (n : ℕ) [NeZero n] :
    (∑ χ : DirichletCharacter ℂ n, ∑ m ∈ Icc 1 (n^2), (χ m).re * vonMangoldt m) =
      (n.totient:ℝ) * ∑ m ∈ Icc 1 (n^2) with m ≡ 1 [MOD n], vonMangoldt m := by
  rw [sum_comm,sum_filter,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have h : (m : ZMod n) = 1 ↔ m ≡ 1 [MOD n] := by
    simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff m 1 n
  rw [← sum_mul,← Complex.re_sum,DirichletCharacter.sum_characters_eq ℂ]
  by_cases hm : m ≡ 1 [MOD n] <;> simp [h,hm]

lemma principal_eval (n : ℕ) [NeZero n] :
    (∑ m ∈ Icc 1 (n^2), ((1 : DirichletCharacter ℂ n) m).re * vonMangoldt m) =
      ∑ m ∈ Icc 1 (n^2) with m.Coprime n, vonMangoldt m := by
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : m.Coprime n
  · have hu := (ZMod.isUnit_iff_coprime m n).mpr hm
    simp [MulChar.one_apply hu,hm]
  · have hu := mt (ZMod.isUnit_iff_coprime m n).mp hm
    simp [MulChar.map_nonunit _ hu,hm]

/-- Cancellation summed over the even nonprincipal characters. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n], 1000 < n →
    -(n : ℝ)^2 / 6 ≤
      ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ n)).filter (fun χ => χ.Even),
        ∑ m ∈ Icc 1 (n^2), (χ m).re * vonMangoldt m

/-- Cancellation summed over the remaining nonprincipal characters. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n], 1000 < n →
    -(n : ℝ)^2 / 6 ≤
      ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ n)).filter (fun χ => ¬ χ.Even),
        ∑ m ∈ Icc 1 (n^2), (χ m).re * vonMangoldt m

lemma total_mass (h₁ : H1) (h₂ : H2) (n : ℕ) [NeZero n] (hn : 1000 < n) :
    (n:ℝ)^2 / 3 ≤
      (n.totient:ℝ) * ∑ m ∈ Icc 1 (n^2) with m ≡ 1 [MOD n], vonMangoldt m := by
  let F (χ : DirichletCharacter ℂ n) := ∑ m ∈ Icc 1 (n^2), (χ m).re * vonMangoldt m
  rw [← orthogonality]
  change _ ≤ ∑ χ, F χ
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ n)),
    ← sum_filter_add_sum_filter_not _ (fun χ => χ.Even)]
  have hp : (n:ℝ)^2 * (2/3) ≤ F 1 := by
    unfold F
    rw [principal_eval]
    exact principal_mass n hn
  exact (show (n:ℝ)^2 / 3 ≤ (n:ℝ)^2 * (2/3) + (-(n:ℝ)^2 / 6 + -(n:ℝ)^2 / 6) by
    linarith).trans (add_le_add hp (add_le_add (h₁ n hn) (h₂ n hn)))

theorem main : H1 → H2 → OMA.R_oeis_a085053_R1.H2 := by
  intro h₁ h₂ n hn0 hn
  let : NeZero n := ⟨hn0.ne'⟩
  have total := total_mass h₁ h₂ n hn
  have proper := proper_mass n hn
  obtain ⟨p,hp,pr⟩ : ∃ p ∈ (Icc 1 (n^2)).filter (fun m => m ≡ 1 [MOD n]), p.Prime := by
    by_contra! miss
    have eq : (Icc 1 (n^2)).filter (fun m => m ≡ 1 [MOD n] ∧ ¬ m.Prime) =
        (Icc 1 (n^2)).filter (fun m => m ≡ 1 [MOD n]) := by
      rw [← filter_filter]
      exact filter_eq_self.mpr miss
    rw [eq] at proper
    exact total.not_gt proper
  obtain ⟨hI,ho⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := mem_Icc.mp hI
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' lo).mp ho.symm
  have h : n*k+1 = p := by omega
  refine ⟨k,?_,?_,by rwa [h]⟩
  · by_contra! h0
    obtain rfl : k = 0 := by omega
    exact pr.ne_one (by simpa using h.symm)
  · apply Nat.le_of_mul_le_mul_left _ hn0
    rw [← pow_two]
    omega
end OMA.R_oeis_a085053_R1_H2_R2
