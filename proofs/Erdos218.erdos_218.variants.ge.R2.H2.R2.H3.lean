-- Credit: @longvvy
import OMAReductions.R_Erdos218_erdos_218_variants_ge_R2_H2_R2

/-!
Three-shift Selberg upper sieve bound for prime triples (p, p - d, p + e):
- CrtCount: Chinese Remainder Theorem root count for x(x - d)(x + e) ≡ 0 (mod r) in intervals.
- SieveLower: elementary harmonic-cube lower bound on the truncated Selberg sum S(Z) without Mertens.
- OMA.Erdos218H3: optimal Lambda-squared Selberg weights on Mathlib's BoundingSieve at level Z = X^(1/8).
-/
namespace OMA.Erdos218H3.CrtCount

open Finset

/-- The cubic whose roots are counted. -/
def poly (d e : ℕ) {R : Type*} [CommRing R] (x : R) : R := x * (x - d) * (x + e)

lemma map_poly (d e : ℕ) {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (g : F) (x : R) :
    g (poly d e x) = poly d e (g x) := by
  simp [poly, map_sub, map_mul, map_add, map_natCast]

lemma poly_prod (d e : ℕ) {R S : Type*} [CommRing R] [CommRing S] (y : R × S) :
    poly d e y = (poly d e y.1, poly d e y.2) := by
  ext <;> simp [poly]

/-- Number of residues in a progression inside an interval. -/
lemma residue_bound (A B r v : ℕ) (hr : 0 < r) (hAB : A ≤ B) :
    |(((Finset.Ico A B).filter (fun n => n ≡ v [MOD r])).card : ℝ) - ((B : ℝ) - A) / r| ≤ 1 := by
  have h := Nat.Ico_filter_modEq_card A B hr v
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr
  have hXY : ((A : ℚ) - v) / r ≤ ((B : ℚ) - v) / r := by
    apply div_le_div_of_nonneg_right _ hrq.le
    have : (A : ℚ) ≤ B := by exact_mod_cast hAB
    linarith
  have hmono := Int.ceil_mono hXY
  rw [max_eq_left (by omega)] at h
  have h1 := Int.le_ceil (((B : ℚ) - v) / r)
  have h2 := Int.ceil_lt_add_one (((B : ℚ) - v) / r)
  have h3 := Int.le_ceil (((A : ℚ) - v) / r)
  have h4 := Int.ceil_lt_add_one (((A : ℚ) - v) / r)
  have hq : (((Finset.Ico A B).filter (fun n => n ≡ v [MOD r])).card : ℚ)
      = ((⌈((B : ℚ) - v) / r⌉ - ⌈((A : ℚ) - v) / r⌉ : ℤ) : ℚ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) h
  have hdiff : ((B : ℚ) - A) / r = ((B : ℚ) - v) / r - ((A : ℚ) - v) / r := by
    rw [← sub_div]; congr 1; ring
  have key : |(((Finset.Ico A B).filter (fun n => n ≡ v [MOD r])).card : ℚ)
      - ((B : ℚ) - A) / r| ≤ 1 := by
    rw [hq, hdiff, abs_le]; push_cast; constructor <;> linarith
  have := (Rat.cast_le (K := ℝ)).mpr key
  push_cast at this
  exact this

lemma card_mul (d e m n : ℕ) (h : m.Coprime n) :
    Nat.card {x : ZMod (m * n) // poly d e x = 0} =
      Nat.card {x : ZMod m // poly d e x = 0} * Nat.card {x : ZMod n // poly d e x = 0} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let g := ZMod.chineseRemainder h
  refine (g.toEquiv.subtypeEquiv (q := fun y : ZMod m × ZMod n =>
    poly d e y.1 = 0 ∧ poly d e y.2 = 0) (fun x => ?_)).trans
    (Equiv.subtypeProdEquivProd (p := fun a : ZMod m => poly d e a = 0)
      (q := fun b : ZMod n => poly d e b = 0))
  have hx : poly d e x = 0 ↔ g (poly d e x) = 0 := (map_eq_zero_iff g g.injective).symm
  rw [hx]
  show g (poly d e x) = 0 ↔ poly d e (g x).1 = 0 ∧ poly d e (g x).2 = 0
  rw [map_poly, poly_prod, Prod.mk_eq_zero]

lemma card_prime (d e q : ℕ) (hq : q.Prime) (hd : ¬ q ∣ d) (he : ¬ q ∣ e) (hde : ¬ q ∣ (d + e)) :
    Nat.card {x : ZMod q // poly d e x = 0} = 3 := by
  have := Fact.mk hq
  have hiff : ∀ x : ZMod q, poly d e x = 0 ↔ x ∈ ({0, (d : ZMod q), -(e : ZMod q)} : Finset _) := by
    intro x
    simp [poly, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  have hd' : (d : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hd
  have he' : (e : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact he
  have hde' : ((d + e : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hde
  push_cast at hde'
  refine Finset.card_eq_three.mpr ⟨0, d, -e, hd'.symm, ?_, ?_, rfl⟩
  · intro h; exact he' (neg_eq_zero.mp h.symm)
  · intro h; apply hde'; rw [h]; ring

lemma card_one (d e : ℕ) : Nat.card {x : ZMod 1 // poly d e x = 0} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim (α := Fin 1) a.1 b.1)⟩,
    ⟨⟨0, by simp [poly]⟩⟩⟩

lemma card_prod (d e : ℕ) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ d ∧ ¬ q ∣ e ∧ ¬ q ∣ (d + e)) :
    Nat.card {x : ZMod (∏ q ∈ S, q) // poly d e x = 0} = 3 ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact card_one d e
  | @insert q S hqS ih =>
    have hq := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ d ∧ ¬ p ∣ e ∧ ¬ p ∣ (d + e) :=
      fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      rw [Nat.coprime_primes hq.1 (hS' p hp).1]
      rintro rfl
      exact hqS hp
    rw [Finset.prod_insert hqS, card_mul d e _ _ hcop, card_prime d e q hq.1 hq.2.1 hq.2.2.1
      hq.2.2.2, ih hS', Finset.card_insert_of_notMem hqS, pow_succ, mul_comm]

theorem count_roots_interval (d e r A B : ℕ) (hr : Squarefree r)
    (hq : ∀ q ∈ r.primeFactors, ¬ q ∣ d ∧ ¬ q ∣ e ∧ ¬ q ∣ (d + e))
    (hA : d ≤ A) (hAB : A ≤ B) :
    |(((Finset.Ico A B).filter (fun n => r ∣ n * (n - d) * (n + e))).card : ℝ)
      - (3 : ℝ) ^ r.primeFactors.card * ((B : ℝ) - A) / r| ≤ (3 : ℝ) ^ r.primeFactors.card := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have : NeZero r := ⟨hr0⟩
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  set T : Finset (ZMod r) := Finset.univ.filter (fun x : ZMod r => poly d e x = 0) with hTdef
  have hTcard : T.card = 3 ^ r.primeFactors.card := by
    have h := card_prod d e r.primeFactors
      (fun q hq' => ⟨Nat.prime_of_mem_primeFactors hq', hq q hq'⟩)
    rw [Nat.prod_primeFactors_of_squarefree hr] at h
    rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hiff : ∀ n ∈ Finset.Ico A B,
      (r ∣ n * (n - d) * (n + e) ↔ poly d e (n : ZMod r) = 0) := by
    intro n hn
    have hdn : d ≤ n := le_trans hA (Finset.mem_Ico.mp hn).1
    rw [← ZMod.natCast_eq_zero_iff]
    simp [poly, Nat.cast_sub hdn]
  have hsplit : ((Finset.Ico A B).filter (fun n => r ∣ n * (n - d) * (n + e))).card
      = ∑ x ∈ T, ((Finset.Ico A B).filter (fun n => n ≡ x.val [MOD r])).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n : ℕ => (n : ZMod r)) (t := T)]
    · apply Finset.sum_congr rfl
      intro x hx
      congr 1
      ext n
      simp only [Finset.mem_filter]
      have hx' : poly d e x = 0 := by simpa [hTdef] using hx
      have hmod : ((n : ZMod r) = x ↔ n ≡ x.val [MOD r]) := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, hmod.mp h3⟩
      · rintro ⟨h1, h3⟩
        have h4 := hmod.mpr h3
        refine ⟨⟨h1, (hiff n h1).mpr ?_⟩, h4⟩
        rw [h4]; exact hx'
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter] at hn
      simp only [Finset.mem_coe, hTdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hiff n hn.1).mp hn.2
  rw [hsplit, Nat.cast_sum]
  have hmain : (3 : ℝ) ^ r.primeFactors.card * ((B : ℝ) - A) / r
      = ∑ x ∈ T, (((B : ℝ) - A) / r) := by
    rw [Finset.sum_const, nsmul_eq_mul, hTcard]; push_cast; ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ x ∈ T, |(((Finset.Ico A B).filter (fun n => n ≡ x.val [MOD r])).card : ℝ)
          - ((B : ℝ) - A) / r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ T, (1 : ℝ) :=
        Finset.sum_le_sum (fun x _ => residue_bound A B r x.val hrpos hAB)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hTcard]; push_cast; ring

end OMA.Erdos218H3.CrtCount

namespace OMA.Erdos218H3.SieveLower

open Finset

lemma prod_subset_ge {s t : Finset ℕ} (h : s ⊆ t) (f : ℕ → ℝ) (h0 : ∀ x ∈ t, 0 ≤ f x)
    (h1 : ∀ x ∈ t, f x ≤ 1) : ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  rw [← Finset.prod_sdiff h]
  have hA : ∏ x ∈ t \ s, f x ≤ 1 :=
    Finset.prod_le_one (fun x hx => h0 x (Finset.sdiff_subset hx))
      (fun x hx => h1 x (Finset.sdiff_subset hx))
  have hB : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => h0 x (h hx))
  nlinarith

lemma prod_insert_ge (a : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) (h0 : ∀ x ∈ insert a s, 0 ≤ f x)
    (h1 : f a ≤ 1) : f a * ∏ x ∈ s, f x ≤ ∏ x ∈ insert a s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    have : 0 ≤ ∏ x ∈ s, f x := prod_nonneg (fun x hx => h0 x (mem_insert_of_mem hx))
    nlinarith
  · rw [prod_insert ha]

-- The constant from the primes dividing D

noncomputable def rho (n : ℕ) : ℝ := if n < 5 then 5 / 16 else 1 - 9 / (n : ℝ) ^ 2

lemma rho_bounds (n : ℕ) : 0 ≤ rho n ∧ rho n ≤ 1 := by
  unfold rho
  split_ifs with h
  · norm_num
  · rw [not_lt] at h
    have hn : (5 : ℝ) ≤ n := by exact_mod_cast h
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    · have : 0 ≤ 9 / (n : ℝ) ^ 2 := by positivity
      linarith

lemma rho_le (n : ℕ) (hn : 2 ≤ n) : rho n ≤ (1 + 3 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ 3 := by
  unfold rho
  split_ifs with h
  · interval_cases n <;> norm_num
  · rw [not_lt] at h
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast h
    have e1 : 3 / (n : ℝ) = 3 * (1 / n) := by ring
    have e2 : 9 / (n : ℝ) ^ 2 = 9 * (1 / n) ^ 2 := by ring
    rw [e1, e2]
    have hx0 : 0 < 1 / (n : ℝ) := by positivity
    have hx1 : 1 / (n : ℝ) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    set x := 1 / (n : ℝ)
    have h3 : 0 ≤ 3 + 8 * x - 3 * x ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg x) h3]

lemma prod_rho_Icc (k : ℕ) : ∏ n ∈ Icc 2 (k + 4), rho n =
    (5 / 16) ^ 3 * (4 / 35) * (((k : ℝ) + 5) * (k + 6) * (k + 7) / ((k + 2) * (k + 3) * (k + 4))) := by
  induction k with
  | zero =>
    rw [show (Icc 2 (0 + 4) : Finset ℕ) = {2, 3, 4} by decide]
    simp [rho]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, Finset.prod_Icc_succ_top (by omega), ih]
    have : ¬ (k + 4 + 1 < 5) := by omega
    simp only [rho, this, if_false]
    push_cast
    field_simp
    ring

lemma prod_rho_ge (D : ℕ) : (5 / 16 : ℝ) ^ 3 * (4 / 35) ≤ ∏ n ∈ Icc 2 D, rho n := by
  calc (5 / 16 : ℝ) ^ 3 * (4 / 35) ≤ ∏ n ∈ Icc 2 (D + 4), rho n := by
        rw [prod_rho_Icc]
        have hD : (0 : ℝ) ≤ D := by positivity
        have h1 : (1 : ℝ) ≤ ((D : ℝ) + 5) * (D + 6) * (D + 7) / ((D + 2) * (D + 3) * (D + 4)) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg hD hD]
        exact le_mul_of_one_le_right (by norm_num) h1
    _ ≤ _ := prod_subset_ge (Icc_subset_Icc le_rfl (by omega)) rho
        (fun x _ => (rho_bounds x).1) (fun x _ => (rho_bounds x).2)

lemma const_bound (D : ℕ) : (5 / 16 : ℝ) ^ 3 * (4 / 35) ≤
    ∏ p ∈ D.primeFactors, ((1 + 3 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ 3) := by
  calc _ ≤ ∏ n ∈ Icc 2 D, rho n := prod_rho_ge D
    _ ≤ ∏ n ∈ D.primeFactors, rho n := by
        apply prod_subset_ge _ rho (fun x _ => (rho_bounds x).1) (fun x _ => (rho_bounds x).2)
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have := Nat.le_of_mem_primeFactors hp
        simp only [mem_Icc]
        exact ⟨hpp.two_le, this⟩
    _ ≤ _ := Finset.prod_le_prod (fun p _ => (rho_bounds p).1)
        (fun p hp => rho_le p (Nat.prime_of_mem_primeFactors hp).two_le)

-- Harmonic sums over integers free of a set of primes

lemma coprime_harmonic (w : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) * (∑ a ∈ Icc 1 w, (1 : ℝ) / a) ≤
      ∑ a ∈ (Icc 1 w).filter (fun a => ∀ p ∈ P, ¬ p ∣ a), (1 : ℝ) / a := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    have hp1 : 1 ≤ p := hP p (mem_insert_self p P)
    have ih' := ih (fun q hq => hP q (mem_insert_of_mem hq))
    rw [prod_insert hpP]
    have hp' : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a)) (fun a => p ∣ a) (fun a => (1 : ℝ) / a)
    have hfirst : ∑ a ∈ ((Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a)).filter (fun a => ¬ p ∣ a),
        (1 : ℝ) / a = ∑ a ∈ (Icc 1 w).filter (fun a => ∀ q ∈ insert p P, ¬ q ∣ a), (1 : ℝ) / a := by
      rw [Finset.filter_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a
      simp only [mem_filter, Finset.forall_mem_insert]
      tauto
    have hsub : ((Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a)).filter (fun a => p ∣ a) ⊆
        ((Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a)).image (fun b => p * b) := by
      intro a ha
      simp only [mem_filter, mem_Icc] at ha
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨b, rfl⟩⟩ := ha
      rw [mem_image]
      refine ⟨b, ?_, rfl⟩
      simp only [mem_filter, mem_Icc]
      have hb : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with h | h
        · subst h; simp at h1
        · exact h
      refine ⟨⟨hb, ?_⟩, ?_⟩
      · nlinarith
      · intro q hq hqb; exact h3 q hq (Dvd.dvd.mul_left hqb p)
    have hsecond : ∑ a ∈ ((Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a)).filter (fun a => p ∣ a),
        (1 : ℝ) / a ≤ (∑ a ∈ (Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a), (1 : ℝ) / a) / p := by
      calc _ ≤ ∑ a ∈ ((Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a)).image (fun b => p * b),
            (1 : ℝ) / a := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ b ∈ (Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a), (1 : ℝ) / ((p * b : ℕ) : ℝ) :=
            sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)
        _ = _ := by
            rw [Finset.sum_div]
            apply sum_congr rfl
            intro b _
            push_cast
            rw [div_div, mul_comm]
    calc (1 - 1 / (p : ℝ)) * (∏ q ∈ P, (1 - 1 / (q : ℝ))) * (∑ a ∈ Icc 1 w, (1 : ℝ) / a)
        = (1 - 1 / (p : ℝ)) * ((∏ q ∈ P, (1 - 1 / (q : ℝ))) * (∑ a ∈ Icc 1 w, (1 : ℝ) / a)) := by
          ring
      _ ≤ (1 - 1 / (p : ℝ)) * ∑ a ∈ (Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a), (1 : ℝ) / a :=
          mul_le_mul_of_nonneg_left ih' hp'
      _ ≤ _ := by
          rw [← hfirst]
          have e : (1 - 1 / (p : ℝ)) *
              ∑ a ∈ (Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a), (1 : ℝ) / a =
              (∑ a ∈ (Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a), (1 : ℝ) / a) -
              (∑ a ∈ (Icc 1 w).filter (fun a => ∀ q ∈ P, ¬ q ∣ a), (1 : ℝ) / a) / p := by
            field_simp
          rw [e]
          linarith

lemma log_le_harm (w : ℕ) : Real.log ((w : ℝ) + 1) ≤ ∑ a ∈ Icc 1 w, (1 : ℝ) / a := by
  have := log_add_one_le_harmonic w
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [one_div] using this

-- Geometric series bound

lemma geom_bound (q : ℕ) (hq : 5 ≤ q) (n : ℕ) :
    (∑ e ∈ (range n ×ˢ range n ×ˢ range n).erase (0, 0, 0),
      ((1 : ℝ) / q) ^ (e.1 + e.2.1 + e.2.2)) ≤ 3 / ((q : ℝ) - 3) := by
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hq3 : (0 : ℝ) < q - 3 := by linarith
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  have hpos : (0 : ℝ) < 3 / ((q : ℝ) - 3) := by positivity
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp; exact hpos.le
  set x : ℝ := 1 / q with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hs : ∑ i ∈ range n, x ^ i ≤ q / ((q : ℝ) - 1) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hx0 hx1
    rw [← Finset.range_eq_Ico, pow_zero] at this
    calc _ ≤ 1 / (1 - x) := this
      _ = q / ((q : ℝ) - 1) := by rw [hx]; field_simp
  have hs0 : 0 ≤ ∑ i ∈ range n, x ^ i := sum_nonneg (fun i _ => pow_nonneg hx0 i)
  have hmem : ((0 : ℕ), (0 : ℕ), (0 : ℕ)) ∈ range n ×ˢ range n ×ˢ range n := by
    simp [hn]
  have hfull : ∑ e ∈ range n ×ˢ range n ×ˢ range n, x ^ (e.1 + e.2.1 + e.2.2) =
      (∑ i ∈ range n, x ^ i) ^ 3 := by
    rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_product, pow_add, mul_assoc]
  rw [Finset.sum_erase_eq_sub hmem, hfull]
  simp only [add_zero, pow_zero]
  have h3 : (∑ i ∈ range n, x ^ i) ^ 3 ≤ (q / ((q : ℝ) - 1)) ^ 3 := pow_le_pow_left₀ hs0 hs 3
  have h4 : ((q : ℝ) / (q - 1)) ^ 3 ≤ 1 + 3 / ((q : ℝ) - 3) := by
    have e : 1 + 3 / ((q : ℝ) - 3) = q / (q - 3) := by field_simp; ring
    rw [e, div_pow, div_le_div_iff₀ (pow_pos hq1 3) hq3]
    nlinarith
  linarith

-- The fibre bound

lemma fz {n q : ℕ} (h : q ∉ n.primeFactors) : n.factorization q = 0 := by
  rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at h

lemma eq_of_fact (T : Finset ℕ) {a a' : ℕ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hs : a.primeFactors ⊆ T) (hs' : a'.primeFactors ⊆ T)
    (h : ∀ q ∈ T, a.factorization q = a'.factorization q) : a = a' := by
  apply Nat.factorization_inj ha ha'
  ext q
  by_cases hq : q ∈ T
  · exact h q hq
  · rw [fz (fun h' => hq (hs h')), fz (fun h' => hq (hs' h'))]

lemma prod_pf_pow (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, ((p : ℝ)) ^ (n.factorization p) = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at this
  exact_mod_cast this

lemma fiber_bound (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 5 ≤ q) (w : ℕ) :
    (∑ x ∈ (Icc 1 w ×ˢ Icc 1 w ×ˢ Icc 1 w).filter
        (fun x : ℕ × ℕ × ℕ => (x.1 * x.2.1 * x.2.2).primeFactors = T),
      (1 : ℝ) / ((x.1 : ℝ) * x.2.1 * x.2.2)) ≤ ∏ q ∈ T, (3 / ((q : ℝ) - 3)) := by
  classical
  set E : Finset (ℕ × ℕ × ℕ) := (range (w + 1) ×ˢ range (w + 1) ×ˢ range (w + 1)).erase (0, 0, 0)
    with hE
  have step1 : ∏ q ∈ T, (∑ e ∈ E, ((1 : ℝ) / q) ^ (e.1 + e.2.1 + e.2.2)) ≤
      ∏ q ∈ T, (3 / ((q : ℝ) - 3)) :=
    Finset.prod_le_prod (fun q _ => sum_nonneg (fun e _ => by positivity))
      (fun q hq => geom_bound q (hT q hq).2 (w + 1))
  rw [Finset.prod_sum] at step1
  refine le_trans ?_ step1
  set F := (Icc 1 w ×ˢ Icc 1 w ×ˢ Icc 1 w).filter
    (fun x : ℕ × ℕ × ℕ => (x.1 * x.2.1 * x.2.2).primeFactors = T) with hF
  have hFm : ∀ x ∈ F, x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ x.1 ≤ w ∧ x.2.1 ≤ w ∧ x.2.2 ≤ w ∧
      (x.1 * x.2.1 * x.2.2).primeFactors = T := by
    intro x hx
    simp only [hF, mem_filter, mem_product, mem_Icc] at hx
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, hx.2⟩
  let φ : ℕ × ℕ × ℕ → ((q : ℕ) → q ∈ T → ℕ × ℕ × ℕ) := fun x q _ =>
    (x.1.factorization q, x.2.1.factorization q, x.2.2.factorization q)
  let G : ((q : ℕ) → q ∈ T → ℕ × ℕ × ℕ) → ℝ := fun p =>
    ∏ y ∈ T.attach, ((1 : ℝ) / y) ^ ((p y y.2).1 + (p y y.2).2.1 + (p y y.2).2.2)
  have hG0 : ∀ p, 0 ≤ G p := fun p => prod_nonneg (fun y _ => by positivity)
  have hval : ∀ x ∈ F, (1 : ℝ) / ((x.1 : ℝ) * x.2.1 * x.2.2) = G (φ x) := by
    intro x hx
    obtain ⟨h1, h2, h3, -, -, -, hT'⟩ := hFm x hx
    have hn : x.1 * x.2.1 * x.2.2 ≠ 0 := by positivity
    show _ = ∏ y ∈ T.attach, ((1 : ℝ) / y) ^ (x.1.factorization y + x.2.1.factorization y +
      x.2.2.factorization y)
    rw [Finset.prod_attach T (fun q => ((1 : ℝ) / q) ^ (x.1.factorization q +
      x.2.1.factorization q + x.2.2.factorization q))]
    have hfac : ∀ q, x.1.factorization q + x.2.1.factorization q + x.2.2.factorization q =
        (x.1 * x.2.1 * x.2.2).factorization q := by
      intro q
      rw [Nat.factorization_mul (by positivity) h3, Nat.factorization_mul h1 h2]
      simp
    simp_rw [hfac, one_div_pow]
    rw [Finset.prod_div_distrib, prod_const_one, ← hT', prod_pf_pow _ hn]
    push_cast
    ring
  have hinj : Set.InjOn φ F := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2, hx3, -, -, -, hxT⟩ := hFm x hx
    obtain ⟨hy1, hy2, hy3, -, -, -, hyT⟩ := hFm y hy
    have key : ∀ q ∈ T, x.1.factorization q = y.1.factorization q ∧
        x.2.1.factorization q = y.2.1.factorization q ∧
        x.2.2.factorization q = y.2.2.factorization q := by
      intro q hq
      have := congr_fun (congr_fun hxy q) hq
      simp only [φ, Prod.mk.injEq] at this
      exact this
    have hnx : x.1 * x.2.1 * x.2.2 ≠ 0 := by positivity
    have hny : y.1 * y.2.1 * y.2.2 ≠ 0 := by positivity
    have sx1 : x.1.primeFactors ⊆ T := hxT ▸ Nat.primeFactors_mono
      (Dvd.intro (x.2.1 * x.2.2) (by ring)) hnx
    have sx2 : x.2.1.primeFactors ⊆ T := hxT ▸ Nat.primeFactors_mono
      (Dvd.intro (x.1 * x.2.2) (by ring)) hnx
    have sx3 : x.2.2.primeFactors ⊆ T := hxT ▸ Nat.primeFactors_mono
      (Dvd.intro_left _ rfl) hnx
    have sy1 : y.1.primeFactors ⊆ T := hyT ▸ Nat.primeFactors_mono
      (Dvd.intro (y.2.1 * y.2.2) (by ring)) hny
    have sy2 : y.2.1.primeFactors ⊆ T := hyT ▸ Nat.primeFactors_mono
      (Dvd.intro (y.1 * y.2.2) (by ring)) hny
    have sy3 : y.2.2.primeFactors ⊆ T := hyT ▸ Nat.primeFactors_mono
      (Dvd.intro_left _ rfl) hny
    have e1 := eq_of_fact T hx1 hy1 sx1 sy1 (fun q hq => (key q hq).1)
    have e2 := eq_of_fact T hx2 hy2 sx2 sy2 (fun q hq => (key q hq).2.1)
    have e3 := eq_of_fact T hx3 hy3 sx3 sy3 (fun q hq => (key q hq).2.2)
    exact Prod.ext e1 (Prod.ext e2 e3)
  have himg : F.image φ ⊆ T.pi (fun _ => E) := by
    intro p hp
    rw [mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨h1, h2, h3, hw1, hw2, hw3, hT'⟩ := hFm x hx
    rw [Finset.mem_pi]
    intro q hq
    have hqT := hq
    rw [← hT', Nat.mem_primeFactors] at hqT
    obtain ⟨hqp, hqd, -⟩ := hqT
    simp only [φ, hE, mem_erase, mem_product, mem_range, ne_eq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      rcases (Nat.Prime.dvd_mul hqp).mp hqd with hab | hc
      · rcases (Nat.Prime.dvd_mul hqp).mp hab with ha | hb
        · have := hqp.factorization_pos_of_dvd h1 ha; omega
        · have := hqp.factorization_pos_of_dvd h2 hb; omega
      · have := hqp.factorization_pos_of_dvd h3 hc; omega
    · have := Nat.factorization_lt q h1; omega
    · have := Nat.factorization_lt q h2; omega
    · have := Nat.factorization_lt q h3; omega
  calc ∑ x ∈ F, (1 : ℝ) / ((x.1 : ℝ) * x.2.1 * x.2.2) = ∑ x ∈ F, G (φ x) := sum_congr rfl hval
    _ = ∑ p ∈ F.image φ, G p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ T.pi (fun _ => E), G p := sum_le_sum_of_subset_of_nonneg himg (fun p _ _ => hG0 p)

-- Main inequality: the cube of a harmonic sum is below the Selberg sum

lemma pf_sub_of_dvd (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 5 ≤ q) (l : ℕ)
    (hl : l ∣ ∏ q ∈ Q, q) : l.primeFactors ⊆ Q := by
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := (Nat.dvd_of_mem_primeFactors hq).trans hl
  obtain ⟨q', hq', hqq'⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hqd
  rwa [(Nat.prime_dvd_prime_iff_eq hqp (hQ q' hq').1).mp hqq']

lemma main_ineq (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 5 ≤ q) (w Z : ℕ) (hw : w ^ 3 ≤ Z)
    (X : Finset ℕ) (hX : ∀ a ∈ X, 1 ≤ a ∧ a ≤ w ∧ a.primeFactors ⊆ Q) :
    (∑ a ∈ X, (1 : ℝ) / a) ^ 3 ≤ ∑ l ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (· ≤ Z),
        ∏ q ∈ l.primeFactors, (3 / ((q : ℝ) - 3)) := by
  classical
  have hcube : (∑ a ∈ X, (1 : ℝ) / a) ^ 3 =
      ∑ x ∈ X ×ˢ X ×ˢ X, (1 : ℝ) / ((x.1 : ℝ) * x.2.1 * x.2.2) := by
    rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_product]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; apply sum_congr rfl
    intro c _
    simp only [one_div, mul_inv]; ring
  rw [hcube]
  have hQ0 : ∏ q ∈ Q, q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hQ q hq).1.ne_zero)
  have hmaps : ∀ x ∈ X ×ˢ X ×ˢ X, (∏ q ∈ (x.1 * x.2.1 * x.2.2).primeFactors, q) ∈
      (Nat.divisors (∏ q ∈ Q, q)).filter (· ≤ Z) := by
    intro x hx
    simp only [mem_product] at hx
    obtain ⟨ha1, ha2, ha3⟩ := hX _ hx.1
    obtain ⟨hb1, hb2, hb3⟩ := hX _ hx.2.1
    obtain ⟨hc1, hc2, hc3⟩ := hX _ hx.2.2
    have hn : x.1 * x.2.1 * x.2.2 ≠ 0 := by positivity
    have hsub : (x.1 * x.2.1 * x.2.2).primeFactors ⊆ Q := by
      rw [Nat.primeFactors_mul (by positivity) (by omega), Nat.primeFactors_mul (by omega) (by omega)]
      exact union_subset (union_subset ha3 hb3) hc3
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨Finset.prod_dvd_prod_of_subset _ _ _ hsub, hQ0⟩, ?_⟩
    calc ∏ q ∈ (x.1 * x.2.1 * x.2.2).primeFactors, q ≤ x.1 * x.2.1 * x.2.2 :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd _)
      _ ≤ w * w * w := Nat.mul_le_mul (Nat.mul_le_mul ha2 hb2) hc2
      _ = w ^ 3 := by ring
      _ ≤ Z := hw
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply sum_le_sum
  intro l hl
  have hlQ : l.primeFactors ⊆ Q :=
    pf_sub_of_dvd Q hQ l (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)
  refine le_trans ?_ (fiber_bound l.primeFactors (fun q hq => hQ q (hlQ hq)) w)
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [mem_filter, mem_product] at hx
    obtain ⟨⟨hxa, hxb, hxc⟩, hU⟩ := hx
    obtain ⟨ha1, ha2, -⟩ := hX _ hxa
    obtain ⟨hb1, hb2, -⟩ := hX _ hxb
    obtain ⟨hc1, hc2, -⟩ := hX _ hxc
    simp only [mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, ?_⟩
    rw [← hU, Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  · intro _ _ _; positivity

-- Assembly

lemma exists_cube_root (Z : ℕ) : ∃ w : ℕ, w ^ 3 ≤ Z ∧ Z < (w + 1) ^ 3 := by
  induction Z with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ Z ih =>
    obtain ⟨w, h1, h2⟩ := ih
    by_cases h : Z + 1 < (w + 1) ^ 3
    · exact ⟨w, by omega, h⟩
    · refine ⟨w + 1, not_lt.mp h, ?_⟩
      calc Z + 1 ≤ (w + 1) ^ 3 := h2
        _ < (w + 1 + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)

lemma one_sub_inv_bounds (p : ℕ) (hp : 1 ≤ p) : 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  constructor
  · rw [sub_nonneg, div_le_one (by linarith)]; exact this
  · have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith

theorem selberg_sum_lower : ∃ c : ℝ, 0 < c ∧ ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z → ∀ D : ℕ, 0 < D →
    c * Real.log Z ^ 3 ≤ (∏ q ∈ D.primeFactors, (1 + 3 / (q : ℝ))) *
      ∑ l ∈ (Nat.divisors (∏ q ∈ (Finset.range (Z + 1)).filter
          (fun q => q.Prime ∧ 5 ≤ q ∧ ¬ q ∣ D), q)).filter (· ≤ Z),
        ∏ q ∈ l.primeFactors, (3 / ((q : ℝ) - 3)) := by
  refine ⟨(5 / 16) ^ 3 * (4 / 35) / 729, by norm_num, 1, ?_⟩
  intro Z hZ D hD
  set Q := (Finset.range (Z + 1)).filter (fun q => q.Prime ∧ 5 ≤ q ∧ ¬ q ∣ D) with hQdef
  have hQ : ∀ q ∈ Q, q.Prime ∧ 5 ≤ q := fun q hq => by
    rw [hQdef, mem_filter] at hq; exact ⟨hq.2.1, hq.2.2.1⟩
  obtain ⟨w, hw1, hw2⟩ := exists_cube_root Z
  have hwZ : w ≤ Z := le_trans (Nat.le_self_pow (by norm_num) w) hw1
  set P : Finset ℕ := insert 2 (insert 3 D.primeFactors) with hPdef
  have hP1 : ∀ p ∈ P, 1 ≤ p := by
    intro p hp
    simp only [hPdef, mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · norm_num
    · norm_num
    · exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  set X := (Icc 1 w).filter (fun a => ∀ p ∈ P, ¬ p ∣ a) with hXdef
  have hX : ∀ a ∈ X, 1 ≤ a ∧ a ≤ w ∧ a.primeFactors ⊆ Q := by
    intro a ha
    simp only [hXdef, mem_filter, mem_Icc] at ha
    refine ⟨ha.1.1, ha.1.2, ?_⟩
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqa := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => ha.2 2 (by simp [hPdef]) (h ▸ hqa)
    have hq3 : q ≠ 3 := fun h => ha.2 3 (by simp [hPdef]) (h ▸ hqa)
    have hqD : ¬ q ∣ D := fun h => ha.2 q
      (by simp [hPdef, Nat.mem_primeFactors, hqp, h, hD.ne']) hqa
    have hq4 : q ≠ 4 := fun h => by subst h; norm_num at hqp
    have hqle : q ≤ Z := le_trans (Nat.le_of_dvd (by omega) hqa) (ha.1.2.trans hwZ)
    rw [hQdef, mem_filter, mem_range]
    have := hqp.two_le
    exact ⟨by omega, hqp, by omega, hqD⟩
  have hmain := main_ineq Q hQ w Z hw1 X hX
  have hC3 := coprime_harmonic w P hP1
  have hharm := log_le_harm w
  have hZpos : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hlogZ0 : 0 ≤ Real.log Z := Real.log_nonneg (by exact_mod_cast hZ)
  have hlogZ : Real.log Z ≤ 3 * Real.log ((w : ℝ) + 1) := by
    have e : Real.log (((w : ℝ) + 1) ^ 3) = 3 * Real.log ((w : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    rw [← e]
    apply Real.log_le_log hZpos
    exact_mod_cast hw2.le
  set πD := ∏ p ∈ D.primeFactors, (1 - 1 / (p : ℝ)) with hπDdef
  set πP := ∏ p ∈ P, (1 - 1 / (p : ℝ)) with hπPdef
  have hπD0 : 0 ≤ πD := prod_nonneg (fun p hp =>
    (one_sub_inv_bounds p (Nat.prime_of_mem_primeFactors hp).one_lt.le).1)
  have hπ : πD / 3 ≤ πP := by
    have hf0 : ∀ x ∈ P, 0 ≤ 1 - 1 / (x : ℝ) := fun x hx => (one_sub_inv_bounds x (hP1 x hx)).1
    have s1 := prod_insert_ge 2 (insert 3 D.primeFactors) (fun p => 1 - 1 / (p : ℝ)) hf0
      (by norm_num)
    have s2 := prod_insert_ge 3 D.primeFactors (fun p => 1 - 1 / (p : ℝ))
      (fun x hx => hf0 x (mem_insert_of_mem hx)) (by norm_num)
    have h0' : 0 ≤ (1 - 1 / ((2 : ℕ) : ℝ)) := by norm_num
    have : (1 - 1 / ((2 : ℕ) : ℝ)) * ((1 - 1 / ((3 : ℕ) : ℝ)) * πD) ≤ πP :=
      le_trans (mul_le_mul_of_nonneg_left s2 h0') s1
    norm_num at this
    linarith
  set H := ∑ a ∈ X, (1 : ℝ) / a with hHdef
  have hπP0 : 0 ≤ πP := le_trans (by positivity) hπ
  have hH : πD * Real.log Z / 9 ≤ H := by
    have h1 : πP * Real.log ((w : ℝ) + 1) ≤ H :=
      le_trans (mul_le_mul_of_nonneg_left hharm hπP0) hC3
    have h2 : πP * (Real.log Z / 3) ≤ πP * Real.log ((w : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hπP0
    have h3 : (πD / 3) * (Real.log Z / 3) ≤ πP * (Real.log Z / 3) :=
      mul_le_mul_of_nonneg_right hπ (by positivity)
    have e : πD * Real.log Z / 9 = (πD / 3) * (Real.log Z / 3) := by ring
    linarith
  have hL0 : 0 ≤ πD * Real.log Z / 9 := by positivity
  have hH3 : (πD * Real.log Z / 9) ^ 3 ≤ H ^ 3 := pow_le_pow_left₀ hL0 hH 3
  have hprod0 : 0 ≤ ∏ q ∈ D.primeFactors, (1 + 3 / (q : ℝ)) := prod_nonneg (fun q _ => by positivity)
  have hconst := const_bound D
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at hconst
  calc (5 / 16 : ℝ) ^ 3 * (4 / 35) / 729 * Real.log Z ^ 3
      ≤ ((∏ q ∈ D.primeFactors, (1 + 3 / (q : ℝ))) * πD ^ 3) * Real.log Z ^ 3 / 729 := by
        have : 0 ≤ Real.log Z ^ 3 := by positivity
        nlinarith
    _ = (∏ q ∈ D.primeFactors, (1 + 3 / (q : ℝ))) * (πD * Real.log Z / 9) ^ 3 := by ring
    _ ≤ (∏ q ∈ D.primeFactors, (1 + 3 / (q : ℝ))) * H ^ 3 :=
        mul_le_mul_of_nonneg_left hH3 hprod0
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain hprod0

end OMA.Erdos218H3.SieveLower

namespace OMA.Erdos218H3

open Finset Filter ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius
def Fn (d e n : ℕ) : ℕ := n * (n - d) * (n + e)

def PS (D Z : ℕ) : Finset ℕ := (range (Z + 1)).filter (fun q => q.Prime ∧ 5 ≤ q ∧ ¬ q ∣ D)

def PP (D Z : ℕ) : ℕ := ∏ q ∈ PS D Z, q

lemma mem_PS {D Z q : ℕ} : q ∈ PS D Z ↔ q < Z + 1 ∧ q.Prime ∧ 5 ≤ q ∧ ¬ q ∣ D := by
  simp [PS]

lemma PP_squarefree (D Z : ℕ) : Squarefree (PP D Z) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    fun q hq => (mem_PS.1 hq).2.1.squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (mem_PS.1 hp).2.1 (mem_PS.1 hq).2.1).mpr hpq

lemma PP_ne_zero (D Z : ℕ) : PP D Z ≠ 0 := (PP_squarefree D Z).ne_zero

lemma prime_dvd_PP {D Z q : ℕ} (hq : q.Prime) (h : q ∣ PP D Z) : q ∈ PS D Z := by
  unfold PP at h
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (mem_PS.1 hp).2.1).1 hqp]

noncomputable def nu3 : ArithmeticFunction ℝ := prodPrimeFactors (fun p => (3 : ℝ) / p)

lemma nu3_mult : nu3.IsMultiplicative := IsMultiplicative.prodPrimeFactors _

lemma nu3_apply {n : ℕ} (hn : n ≠ 0) : nu3 n = ∏ p ∈ n.primeFactors, (3 : ℝ) / p :=
  prodPrimeFactors_apply hn

lemma nu3_prime {p : ℕ} (hp : p.Prime) : nu3 p = 3 / p := by
  rw [nu3_apply hp.ne_zero, hp.primeFactors, prod_singleton]

lemma nu3_sqfree {n : ℕ} (hn : Squarefree n) : nu3 n = 3 ^ n.primeFactors.card / n := by
  rw [nu3_apply hn.ne_zero, prod_div_distrib, prod_const, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hn]

lemma Fn_strictMonoOn (d e : ℕ) : StrictMonoOn (Fn d e) (Set.Ioi d) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  unfold Fn
  have h1 : a - d < b - d := by omega
  have h2 : a + e < b + e := by omega
  exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hab h1) h2

noncomputable def sv (X d e Z : ℕ) : BoundingSieve where
  support := (Ioo d X).image (Fn d e)
  prodPrimes := PP (d * e * (d + e)) Z
  prodPrimes_squarefree := PP_squarefree _ _
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((Ioo d X).card : ℝ)
  nu := nu3
  nu_mult := nu3_mult
  nu_pos_of_prime := fun p hp _ => by
    rw [nu3_prime hp]; have := hp.pos; positivity
  nu_lt_one_of_prime := fun p hp hpd => by
    rw [nu3_prime hp]
    have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (mem_PS.1 (prime_dvd_PP hp hpd)).2.2.1
    rw [div_lt_one (by linarith)]; linarith

lemma injOn_Fn (d e X : ℕ) : Set.InjOn (Fn d e) (Ioo d X : Set ℕ) := by
  refine (Fn_strictMonoOn d e).injOn.mono ?_
  intro n hn
  simp only [coe_Ioo, Set.mem_Ioo] at hn
  exact hn.1

lemma multSum_eq (X d e Z r : ℕ) :
    (sv X d e Z).multSum r = (((Ioo d X).filter (fun n => r ∣ Fn d e n)).card : ℝ) := by
  simp only [multSum, sv]
  rw [sum_image (injOn_Fn d e X)]
  rw [← sum_boole]

lemma siftedSum_eq (X d e Z : ℕ) :
    (sv X d e Z).siftedSum =
      (((Ioo d X).filter (fun n => Nat.Coprime (sv X d e Z).prodPrimes (Fn d e n))).card : ℝ) := by
  rw [siftedSum, show (sv X d e Z).support = (Ioo d X).image (Fn d e) from rfl,
    sum_image (injOn_Fn d e X)]
  simp only [show (sv X d e Z).weights = fun _ => (1 : ℝ) from rfl]
  rw [sum_boole]

lemma rem_bound (X d e Z r : ℕ) (hr : r ∣ PP (d * e * (d + e)) Z) :
    |(sv X d e Z).rem r| ≤ 3 ^ r.primeFactors.card := by
  have hsq : Squarefree r := (PP_squarefree _ _).squarefree_of_dvd hr
  have hq : ∀ q ∈ r.primeFactors, ¬ q ∣ d ∧ ¬ q ∣ e ∧ ¬ q ∣ (d + e) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have := (mem_PS.1 (prime_dvd_PP hqp ((Nat.dvd_of_mem_primeFactors hq).trans hr))).2.2.2
    refine ⟨fun h => this ?_, fun h => this ?_, fun h => this ?_⟩
    · exact (h.mul_right e).mul_right _
    · exact (h.mul_left d).mul_right _
    · exact h.mul_left _
  simp only [rem]
  rw [multSum_eq]
  show |_ - nu3 r * ((Ioo d X).card : ℝ)| ≤ _
  rcases le_or_gt (d + 1) X with h | h
  · have hI : Ioo d X = Ico (d + 1) X := by
      ext n; simp only [mem_Ioo, mem_Ico]; omega
    have key := OMA.Erdos218H3.CrtCount.count_roots_interval d e r (d + 1) X hsq hq (by omega) h
    rw [hI, Nat.card_Ico, nu3_sqfree hsq]
    have hc : ((X - (d + 1) : ℕ) : ℝ) = (X : ℝ) - ((d + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub h]
    rw [hc, show (3 : ℝ) ^ r.primeFactors.card / r * ((X : ℝ) - ((d + 1 : ℕ) : ℝ)) =
      3 ^ r.primeFactors.card * ((X : ℝ) - ((d + 1 : ℕ) : ℝ)) / r by ring]
    exact key
  · have hI : Ioo d X = ∅ := by
      ext n; simp only [mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hI]
    simp

lemma sum_moebius_divisors {k : ℕ} (_hk : k ≠ 0) :
    ∑ j ∈ k.divisors, (μ j : ℝ) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f k) (coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [coe_mul_zeta_apply, intCoe_apply, one_apply] at h
  exact h

lemma moebius_interval {l m : ℕ} (hm : Squarefree m) (hlm : l ∣ m) :
    ∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ) = if m = l then (μ l : ℝ) else 0 := by
  obtain ⟨k, rfl⟩ := hlm
  have hl0 : l ≠ 0 := by rintro rfl; simp at hm
  have hk0 : k ≠ 0 := by rintro rfl; simp at hm
  have hcop : Nat.Coprime l k := Nat.coprime_of_squarefree_mul hm
  have himg : (l * k).divisors.filter (fun d => l ∣ d) = k.divisors.image (fun j => l * j) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hd, -⟩, j, rfl⟩
      exact ⟨j, ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hl0) hd, hk0⟩, rfl⟩
    · rintro ⟨j, ⟨hj, -⟩, rfl⟩
      exact ⟨⟨mul_dvd_mul_left l hj, mul_ne_zero hl0 hk0⟩, dvd_mul_right l j⟩
  rw [himg, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0) h)]
  have hmul : ∀ j ∈ k.divisors, (μ (l * j) : ℝ) = μ l * μ j := fun j hj => by
    rw [isMultiplicative_moebius.map_mul_of_coprime
      (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hj))]
    push_cast; ring
  rw [sum_congr rfl hmul, ← mul_sum, sum_moebius_divisors hk0]
  by_cases hk : k = 1
  · simp [hk]
  · have : l * k ≠ l := by
      intro h
      apply hk
      have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0) (h.trans (mul_one l).symm)
      exact this
    simp [hk, this]

section Weights

variable (X d e Z : ℕ)

noncomputable def SS : ℝ :=
  ∑ l ∈ (sv X d e Z).prodPrimes.divisors.filter (· ≤ Z), (sv X d e Z).selbergTerms l

noncomputable def ww (k : ℕ) : ℝ :=
  (μ k : ℝ) / (nu3 k * SS X d e Z) *
    ∑ l ∈ (sv X d e Z).prodPrimes.divisors.filter (fun l => k ∣ l ∧ l ≤ Z),
      (sv X d e Z).selbergTerms l

lemma g_pos {l : ℕ} (hl : l ∈ (sv X d e Z).prodPrimes.divisors) :
    0 < (sv X d e Z).selbergTerms l :=
  selbergTerms_pos (Nat.dvd_of_mem_divisors hl)

lemma SS_pos (hZ : 1 ≤ Z) : 0 < SS X d e Z := by
  refine Finset.sum_pos (fun l hl => g_pos X d e Z (mem_filter.1 hl).1) ⟨1, ?_⟩
  simp only [mem_filter, Nat.mem_divisors, one_dvd, true_and]
  exact ⟨(sv X d e Z).prodPrimes_squarefree.ne_zero, hZ⟩

lemma ww_one (hZ : 1 ≤ Z) : ww X d e Z 1 = 1 := by
  have hS := SS_pos X d e Z hZ
  unfold ww
  rw [moebius_apply_one, Int.cast_one, nu3_mult.map_one]
  have : (sv X d e Z).prodPrimes.divisors.filter (fun l => 1 ∣ l ∧ l ≤ Z) =
      (sv X d e Z).prodPrimes.divisors.filter (· ≤ Z) := by
    simp only [one_dvd, true_and]
  rw [this, ← SS]
  field_simp

lemma ww_inner (hZ : 1 ≤ Z) {l : ℕ} (hl : l ∈ (sv X d e Z).prodPrimes.divisors) :
    (∑ k ∈ (sv X d e Z).prodPrimes.divisors,
      if l ∣ k then (sv X d e Z).nu k * ww X d e Z k else 0) =
      if l ≤ Z then (sv X d e Z).selbergTerms l / SS X d e Z * μ l else 0 := by
  have hS := SS_pos X d e Z hZ
  have hP0 : (sv X d e Z).prodPrimes ≠ 0 := (sv X d e Z).prodPrimes_squarefree.ne_zero
  have h1 : ∀ k ∈ (sv X d e Z).prodPrimes.divisors,
      (if l ∣ k then (sv X d e Z).nu k * ww X d e Z k else 0) =
      ∑ m ∈ (sv X d e Z).prodPrimes.divisors, if l ∣ k ∧ k ∣ m ∧ m ≤ Z then
        (μ k : ℝ) / SS X d e Z * (sv X d e Z).selbergTerms m else 0 := by
    intro k hk
    have hnu' : nu3 k ≠ 0 := nu_ne_zero (Nat.dvd_of_mem_divisors hk)
    by_cases hlk : l ∣ k
    · rw [if_pos hlk]
      unfold ww
      rw [sum_filter, mul_sum, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : k ∣ m ∧ m ≤ Z
      · rw [if_pos hm, if_pos ⟨hlk, hm⟩]
        show nu3 k * _ = _
        field_simp
      · rw [if_neg hm, if_neg (fun h => hm h.2), mul_zero, mul_zero]
    · rw [if_neg hlk]
      exact (sum_eq_zero fun m _ => if_neg fun h => hlk h.1).symm
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ m ∈ (sv X d e Z).prodPrimes.divisors,
      (∑ k ∈ (sv X d e Z).prodPrimes.divisors, if l ∣ k ∧ k ∣ m ∧ m ≤ Z then
        (μ k : ℝ) / SS X d e Z * (sv X d e Z).selbergTerms m else 0) =
      if m = l then (if l ≤ Z then (sv X d e Z).selbergTerms l / SS X d e Z * μ l else 0)
        else 0 := by
    intro m hm
    have hmP : m ∣ (sv X d e Z).prodPrimes := Nat.dvd_of_mem_divisors hm
    have hmsq : Squarefree m := squarefree_of_dvd_prodPrimes hmP
    by_cases hmZ : m ≤ Z
    · have hfilt : (∑ k ∈ (sv X d e Z).prodPrimes.divisors, if l ∣ k ∧ k ∣ m ∧ m ≤ Z then
          (μ k : ℝ) / SS X d e Z * (sv X d e Z).selbergTerms m else 0) =
          (sv X d e Z).selbergTerms m / SS X d e Z *
            ∑ k ∈ m.divisors.filter (fun k => l ∣ k), (μ k : ℝ) := by
        rw [mul_sum, sum_filter]
        rw [← sum_subset (s₁ := m.divisors) (s₂ := (sv X d e Z).prodPrimes.divisors)]
        · refine sum_congr rfl fun k hk => ?_
          have hkm : k ∣ m := Nat.dvd_of_mem_divisors hk
          by_cases hlk : l ∣ k
          · rw [if_pos ⟨hlk, hkm, hmZ⟩, if_pos hlk]; ring
          · rw [if_neg (fun h => hlk h.1), if_neg hlk]
        · intro k hk
          rw [Nat.mem_divisors] at hk ⊢
          exact ⟨hk.1.trans hmP, hP0⟩
        · intro k _ hk
          have : ¬ k ∣ m := fun h => hk (Nat.mem_divisors.2 ⟨h, hmsq.ne_zero⟩)
          rw [if_neg (fun h => this h.2.1)]
      rw [hfilt]
      by_cases hlm : l ∣ m
      · rw [moebius_interval hmsq hlm]
        by_cases hml : m = l
        · subst hml; rw [if_pos rfl, if_pos rfl, if_pos hmZ]
        · rw [if_neg hml, if_neg hml, mul_zero]
      · have hemp : m.divisors.filter (fun k => l ∣ k) = ∅ := by
          ext k
          simp only [mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false, not_and]
          intro hk hlk
          exact hlm (hlk.trans hk.1)
        have hml : m ≠ l := by rintro rfl; exact hlm dvd_rfl
        rw [hemp, sum_empty, mul_zero, if_neg hml]
    · have hz : ∀ k ∈ (sv X d e Z).prodPrimes.divisors, (if l ∣ k ∧ k ∣ m ∧ m ≤ Z then
          (μ k : ℝ) / SS X d e Z * (sv X d e Z).selbergTerms m else 0) = 0 :=
        fun k _ => if_neg fun h => hmZ h.2.2
      rw [sum_congr rfl hz, sum_const_zero]
      by_cases hml : m = l
      · subst hml; rw [if_pos rfl, if_neg hmZ]
      · rw [if_neg hml]
  rw [sum_congr rfl h2, sum_ite_eq' _ l, if_pos hl]

lemma mainSum_ww (hZ : 1 ≤ Z) :
    (sv X d e Z).mainSum (lambdaSquared (ww X d e Z)) = 1 / SS X d e Z := by
  rw [mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hS := SS_pos X d e Z hZ
  have h : ∀ l ∈ (sv X d e Z).prodPrimes.divisors, ((sv X d e Z).selbergTerms l)⁻¹ *
      (∑ k ∈ (sv X d e Z).prodPrimes.divisors,
        if l ∣ k then (sv X d e Z).nu k * ww X d e Z k else 0) ^ 2
      = if l ≤ Z then (sv X d e Z).selbergTerms l / SS X d e Z ^ 2 else 0 := by
    intro l hl
    rw [ww_inner X d e Z hZ hl]
    have hg := g_pos X d e Z hl
    have hμ : (μ l : ℝ) ^ 2 = 1 := by
      have := moebius_sq_eq_one_of_squarefree (squarefree_of_mem_divisors_prodPrimes hl)
      exact_mod_cast this
    split_ifs
    · rw [mul_pow, div_pow, hμ]
      field_simp
    · simp
  rw [sum_congr rfl h, ← sum_filter, ← sum_div, ← SS]
  field_simp

lemma ww_bound (hZ : 1 ≤ Z) {k : ℕ} (hk : k ∈ (sv X d e Z).prodPrimes.divisors) :
    |ww X d e Z k| ≤ if k ≤ Z then (k : ℝ) else 0 := by
  have hS := SS_pos X d e Z hZ
  have hkP := Nat.dvd_of_mem_divisors hk
  have hsq : Squarefree k := squarefree_of_dvd_prodPrimes hkP
  have hnu : 0 < nu3 k := nu_pos_of_dvd_prodPrimes (s := sv X d e Z) hkP
  have hT0 : 0 ≤ ∑ l ∈ (sv X d e Z).prodPrimes.divisors.filter (fun l => k ∣ l ∧ l ≤ Z),
      (sv X d e Z).selbergTerms l :=
    sum_nonneg fun l hl => (g_pos X d e Z (mem_filter.1 hl).1).le
  have hTS : ∑ l ∈ (sv X d e Z).prodPrimes.divisors.filter (fun l => k ∣ l ∧ l ≤ Z),
      (sv X d e Z).selbergTerms l ≤ SS X d e Z := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro l hl
      simp only [mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.2⟩
    · intro l hl _
      exact (g_pos X d e Z (mem_filter.1 hl).1).le
  split_ifs with hkZ
  · unfold ww
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hnu hS), abs_of_nonneg hT0]
    have hμ : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    calc |(μ k : ℝ)| / (nu3 k * SS X d e Z) * _ ≤ 1 / (nu3 k * SS X d e Z) * SS X d e Z :=
          mul_le_mul (div_le_div_of_nonneg_right hμ (mul_pos hnu hS).le) hTS hT0 (by positivity)
      _ = 1 / nu3 k := by field_simp
      _ ≤ k := by
          rw [nu3_sqfree hsq, one_div_div]
          exact div_le_self (Nat.cast_nonneg k) (one_le_pow₀ (by norm_num))
  · have hemp : (sv X d e Z).prodPrimes.divisors.filter (fun l => k ∣ l ∧ l ≤ Z) = ∅ := by
      ext l
      simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hl hkl hlZ
      have := Nat.le_of_dvd (Nat.pos_of_mem_divisors hl) hkl
      omega
    unfold ww
    rw [hemp, sum_empty, mul_zero, abs_zero]

end Weights

lemma three_pow_le {D Z r : ℕ} (hr : r ∣ PP D Z) : (3 : ℝ) ^ r.primeFactors.card ≤ r := by
  have hsq := (PP_squarefree D Z).squarefree_of_dvd hr
  calc (3 : ℝ) ^ r.primeFactors.card = ∏ p ∈ r.primeFactors, (3 : ℝ) := (prod_const _).symm
    _ ≤ ∏ p ∈ r.primeFactors, (p : ℝ) := by
        apply prod_le_prod (fun _ _ => by norm_num) (fun p hp => ?_)
        have := (mem_PS.1 (prime_dvd_PP (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans hr))).2.2.1
        exact_mod_cast (by omega : 3 ≤ p)
    _ = r := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]

lemma errSum_ww (X d e Z : ℕ) (hZ : 1 ≤ Z) :
    (sv X d e Z).errSum (lambdaSquared (ww X d e Z)) ≤ (Z : ℝ) ^ 6 := by
  have hP0 : (sv X d e Z).prodPrimes ≠ 0 := (sv X d e Z).prodPrimes_squarefree.ne_zero
  have hlam : ∀ n ∈ (sv X d e Z).prodPrimes.divisors, |lambdaSquared (ww X d e Z) n| ≤
      ∑ d1 ∈ (sv X d e Z).prodPrimes.divisors, ∑ d2 ∈ (sv X d e Z).prodPrimes.divisors,
        if n = d1.lcm d2 then |ww X d e Z d1| * |ww X d e Z d2| else 0 := by
    intro n hn
    have hnP := Nat.dvd_of_mem_divisors hn
    have hsub : n.divisors ⊆ (sv X d e Z).prodPrimes.divisors := fun x hx =>
      Nat.mem_divisors.2 ⟨(Nat.dvd_of_mem_divisors hx).trans hnP, hP0⟩
    unfold lambdaSquared
    calc _ ≤ ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors,
          if n = d1.lcm d2 then ww X d e Z d1 * ww X d e Z d2 else 0| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors,
          if n = d1.lcm d2 then |ww X d e Z d1| * |ww X d e Z d2| else 0 := by
          gcongr with d1 _
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun d2 _ => ?_))
          split_ifs <;> simp [abs_mul]
      _ ≤ ∑ d1 ∈ (sv X d e Z).prodPrimes.divisors, ∑ d2 ∈ n.divisors,
          if n = d1.lcm d2 then |ww X d e Z d1| * |ww X d e Z d2| else 0 := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro i _ _
          exact sum_nonneg fun j _ => by split_ifs <;> positivity
      _ ≤ _ := by
          gcongr with d1 _
  have hterm : ∀ d1 ∈ (sv X d e Z).prodPrimes.divisors, ∀ d2 ∈ (sv X d e Z).prodPrimes.divisors,
      |ww X d e Z d1| * |ww X d e Z d2| * |(sv X d e Z).rem (d1.lcm d2)| ≤
        (if d1 ≤ Z then (Z : ℝ) ^ 2 else 0) * (if d2 ≤ Z then (Z : ℝ) ^ 2 else 0) := by
    intro d1 hd1 d2 hd2
    have hd1P := Nat.dvd_of_mem_divisors hd1
    have hd2P := Nat.dvd_of_mem_divisors hd2
    have hLP : d1.lcm d2 ∣ PP (d * e * (d + e)) Z := Nat.lcm_dvd hd1P hd2P
    have hrem : |(sv X d e Z).rem (d1.lcm d2)| ≤ (d1 : ℝ) * d2 := by
      refine (rem_bound X d e Z _ hLP).trans ((three_pow_le hLP).trans ?_)
      have := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hd1)
        (Nat.pos_of_mem_divisors hd2)) (Nat.lcm_dvd_mul d1 d2)
      exact_mod_cast this
    have hw1 := ww_bound X d e Z hZ hd1
    have hw2 := ww_bound X d e Z hZ hd2
    split_ifs at hw1 hw2 ⊢ with h1 h2 h2
    · have e1 : (d1 : ℝ) ≤ Z := by exact_mod_cast h1
      have e2 : (d2 : ℝ) ≤ Z := by exact_mod_cast h2
      have p1 : (0 : ℝ) ≤ d1 := Nat.cast_nonneg _
      have p2 : (0 : ℝ) ≤ d2 := Nat.cast_nonneg _
      calc |ww X d e Z d1| * |ww X d e Z d2| * |(sv X d e Z).rem (d1.lcm d2)|
          ≤ (d1 : ℝ) * d2 * (d1 * d2) := by
            apply mul_le_mul (mul_le_mul hw1 hw2 (abs_nonneg _) p1) hrem (abs_nonneg _)
              (mul_nonneg p1 p2)
        _ = ((d1 : ℝ) * d1) * (d2 * d2) := by ring
        _ ≤ ((Z : ℝ) * Z) * (Z * Z) := by gcongr
        _ = (Z : ℝ) ^ 2 * Z ^ 2 := by ring
    · have : ww X d e Z d2 = 0 := abs_nonpos_iff.1 hw2
      rw [this, abs_zero, mul_zero, zero_mul, mul_zero]
    · have : ww X d e Z d1 = 0 := abs_nonpos_iff.1 hw1
      rw [this, abs_zero, zero_mul, zero_mul, zero_mul]
    · have : ww X d e Z d1 = 0 := abs_nonpos_iff.1 hw1
      rw [this, abs_zero, zero_mul, zero_mul, zero_mul]
  have hcard : (((sv X d e Z).prodPrimes.divisors.filter (· ≤ Z)).card : ℝ) ≤ Z := by
    have : (sv X d e Z).prodPrimes.divisors.filter (· ≤ Z) ⊆ Icc 1 Z := by
      intro x hx
      rw [mem_filter] at hx
      exact mem_Icc.2 ⟨Nat.pos_of_mem_divisors hx.1, hx.2⟩
    have := card_le_card this
    rw [Nat.card_Icc] at this
    exact_mod_cast (by omega : _ ≤ Z)
  unfold errSum
  calc ∑ n ∈ (sv X d e Z).prodPrimes.divisors,
        |lambdaSquared (ww X d e Z) n| * |(sv X d e Z).rem n|
      ≤ ∑ n ∈ (sv X d e Z).prodPrimes.divisors,
        (∑ d1 ∈ (sv X d e Z).prodPrimes.divisors, ∑ d2 ∈ (sv X d e Z).prodPrimes.divisors,
          if n = d1.lcm d2 then |ww X d e Z d1| * |ww X d e Z d2| else 0) *
            |(sv X d e Z).rem n| := by
        gcongr with n hn
        exact hlam n hn
    _ = ∑ d1 ∈ (sv X d e Z).prodPrimes.divisors, ∑ d2 ∈ (sv X d e Z).prodPrimes.divisors,
          |ww X d e Z d1| * |ww X d e Z d2| * |(sv X d e Z).rem (d1.lcm d2)| := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun d1 hd1 => ?_
        rw [sum_comm]
        refine sum_congr rfl fun d2 hd2 => ?_
        have hl : d1.lcm d2 ∈ (sv X d e Z).prodPrimes.divisors :=
          Nat.mem_divisors.2 ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd1)
            (Nat.dvd_of_mem_divisors hd2), hP0⟩
        simp_rw [ite_mul, zero_mul]
        rw [sum_ite_eq' _ (d1.lcm d2), if_pos hl]
    _ ≤ ∑ d1 ∈ (sv X d e Z).prodPrimes.divisors, ∑ d2 ∈ (sv X d e Z).prodPrimes.divisors,
          (if d1 ≤ Z then (Z : ℝ) ^ 2 else 0) * (if d2 ≤ Z then (Z : ℝ) ^ 2 else 0) := by
        apply sum_le_sum; intro d1 hd1
        apply sum_le_sum; intro d2 hd2
        exact hterm d1 hd1 d2 hd2
    _ = ((((sv X d e Z).prodPrimes.divisors.filter (· ≤ Z)).card : ℝ) * (Z : ℝ) ^ 2) ^ 2 := by
        rw [← sum_mul_sum, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
        ring
    _ ≤ ((Z : ℝ) * (Z : ℝ) ^ 2) ^ 2 := by gcongr
    _ = (Z : ℝ) ^ 6 := by ring

lemma g_eq (X d e Z l : ℕ) (hl : l ∣ (sv X d e Z).prodPrimes) :
    (sv X d e Z).selbergTerms l = ∏ q ∈ l.primeFactors, (3 / ((q : ℝ) - 3)) := by
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero (sv X d e Z).prodPrimes_squarefree.ne_zero hl
  rw [selbergTerms_apply]
  show nu3 l * ∏ p ∈ l.primeFactors, (1 - nu3 p)⁻¹ = _
  rw [nu3_apply hl0, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h5 : (5 : ℝ) ≤ p := by
    exact_mod_cast (mem_PS.1 (prime_dvd_PP hpp ((Nat.dvd_of_mem_primeFactors hp).trans hl))).2.2.1
  rw [nu3_prime hpp]
  have h1 : (p : ℝ) - 3 ≠ 0 := by linarith
  have h2 : (p : ℝ) ≠ 0 := by linarith
  have h3 : 1 - 3 / (p : ℝ) = ((p : ℝ) - 3) / p := by field_simp
  rw [h3, inv_div]
  field_simp

lemma SS_eq (X d e Z : ℕ) : SS X d e Z = ∑ l ∈ (Nat.divisors (∏ q ∈ (Finset.range (Z + 1)).filter
          (fun q => q.Prime ∧ 5 ≤ q ∧ ¬ q ∣ d * e * (d + e)), q)).filter (· ≤ Z),
        ∏ q ∈ l.primeFactors, (3 / ((q : ℝ) - 3)) := by
  unfold SS
  exact sum_congr rfl fun l hl => g_eq X d e Z l (Nat.dvd_of_mem_divisors (mem_filter.1 hl).1)

lemma count_le (X d e Z : ℕ) (hZ : 1 ≤ Z) :
    ((((range X).filter (fun p => Nat.Prime p ∧ Nat.Prime (p - d) ∧ Nat.Prime (p + e))).card : ℕ) : ℝ)
      ≤ (2 * Z + 1 : ℝ) + X / SS X d e Z + (Z : ℝ) ^ 6 := by
  have hsub : (range X).filter (fun p => Nat.Prime p ∧ Nat.Prime (p - d) ∧ Nat.Prime (p + e)) ⊆
      (range (Z + 1) ∪ Icc (d + 1) (d + Z)) ∪
        (Ioo d X).filter (fun n => Nat.Coprime (sv X d e Z).prodPrimes (Fn d e n)) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    obtain ⟨hpX, hp1, hp2, hp3⟩ := hp
    have h2 : 2 ≤ p - d := hp2.two_le
    simp only [mem_union, mem_range, mem_Icc, mem_filter, mem_Ioo]
    by_cases hpZ : p ≤ Z
    · left; left; omega
    by_cases hpdZ : p - d ≤ Z
    · left; right; omega
    right
    refine ⟨⟨by omega, hpX⟩, ?_⟩
    have cop : ∀ x : ℕ, x.Prime → Z < x → Nat.Coprime (sv X d e Z).prodPrimes x := by
      intro x hx hxZ
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hx).2 fun h => ?_)
      have := (mem_PS.1 (prime_dvd_PP hx h)).1
      omega
    unfold Fn
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (cop p hp1 (by omega))
      (cop _ hp2 (by omega))) (cop _ hp3 (by omega))
  have hA : (((range (Z + 1) ∪ Icc (d + 1) (d + Z))).card : ℝ) ≤ 2 * Z + 1 := by
    have h := card_union_le (range (Z + 1)) (Icc (d + 1) (d + Z))
    rw [card_range, Nat.card_Icc] at h
    have h' : (range (Z + 1) ∪ Icc (d + 1) (d + Z)).card ≤ 2 * Z + 1 := by omega
    exact_mod_cast h'
  have hB : ((((Ioo d X).filter
      (fun n => Nat.Coprime (sv X d e Z).prodPrimes (Fn d e n))).card : ℕ) : ℝ) ≤
        X / SS X d e Z + (Z : ℝ) ^ 6 := by
    rw [← siftedSum_eq]
    refine (siftedSum_le_mainSum_errSum_of_upperMoebius _
      (upperMoebius_lambdaSquared _ (ww_one X d e Z hZ))).trans ?_
    rw [mainSum_ww X d e Z hZ]
    have hS := SS_pos X d e Z hZ
    have htm : (sv X d e Z).totalMass ≤ X := by
      show ((Ioo d X).card : ℝ) ≤ X
      rw [Nat.card_Ioo]
      exact_mod_cast (by omega : X - d - 1 ≤ X)
    have herr := errSum_ww X d e Z hZ
    calc (sv X d e Z).totalMass * (1 / SS X d e Z) + _
        ≤ X * (1 / SS X d e Z) + (Z : ℝ) ^ 6 := by gcongr
      _ = _ := by ring
  calc _ ≤ ((((range (Z + 1) ∪ Icc (d + 1) (d + Z)) ∪
        (Ioo d X).filter (fun n => Nat.Coprime (sv X d e Z).prodPrimes (Fn d e n))).card : ℕ) : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ (((range (Z + 1) ∪ Icc (d + 1) (d + Z))).card : ℝ) + ((((Ioo d X).filter
      (fun n => Nat.Coprime (sv X d e Z).prodPrimes (Fn d e n))).card : ℕ) : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ _ := by linarith

lemma log_cube_eventually (Z₀ : ℕ) : ∀ᶠ Z : ℕ in atTop, Z₀ ≤ Z ∧ 256 ≤ Z ∧
    4 * (8 * Real.log 2 + 8 * Real.log Z) ^ 3 ≤ (Z : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop (max Z₀ 36864)] with Z hZm
  have hZ36 : 36864 ≤ Z := le_of_max_le_right hZm
  refine ⟨le_of_max_le_left hZm, by omega, ?_⟩
  have hZr : (36864 : ℝ) ≤ Z := by exact_mod_cast hZ36
  have hZpos : (0 : ℝ) < Z := by positivity
  have hlog6 : Real.log Z ≤ 6 * (Z : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 : Real.log ((Z : ℝ) ^ (1 / 6 : ℝ)) = (1 / 6 : ℝ) * Real.log Z :=
      Real.log_rpow hZpos _
    have h2 : Real.log ((Z : ℝ) ^ (1 / 6 : ℝ)) ≤ (Z : ℝ) ^ (1 / 6 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hZpos _)
    linarith
  have h192 : (192 : ℝ) ≤ (Z : ℝ) ^ (1 / 2 : ℝ) := by
    calc (192 : ℝ) = ((192 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (Z : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hZ : Real.log Z ≤ (1 / 32) * (Z : ℝ) ^ (2 / 3 : ℝ) := by
    have hadd : (Z : ℝ) ^ (1 / 2 : ℝ) * (Z : ℝ) ^ (1 / 6 : ℝ) = (Z : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hZpos]; norm_num
    have hmul : 6 * (Z : ℝ) ^ (1 / 6 : ℝ) ≤ (1 / 32) * (Z : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← hadd]
      have : (0 : ℝ) ≤ (Z : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hZpos.le _
      nlinarith
    linarith
  have hlogZ : Real.log 2 ≤ Real.log Z := Real.log_le_log (by norm_num) (by linarith)
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 8 * Real.log 2 + 8 * Real.log Z ≤ (1 / 2) * (Z : ℝ) ^ (2 / 3 : ℝ) := by linarith
  have h2 : ((Z : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (Z : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZpos.le]
    norm_num
  have h0 : 0 ≤ 8 * Real.log 2 + 8 * Real.log Z := by linarith
  calc 4 * (8 * Real.log 2 + 8 * Real.log Z) ^ 3 ≤ 4 * ((1 / 2) * (Z : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
        gcongr
    _ = (1 / 2) * (Z : ℝ) ^ 2 := by rw [mul_pow, h2]; ring
    _ ≤ (Z : ℝ) ^ 2 := by nlinarith [sq_nonneg (Z : ℝ)]

theorem H3_proof : OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R2.H3 := by
  obtain ⟨c, hc, Z₀, hlow⟩ := OMA.Erdos218H3.SieveLower.selberg_sum_lower
  refine ⟨4096 / c + 1, by positivity, ?_⟩
  have hZev := log_cube_eventually Z₀
  have htend : Tendsto (fun X : ℕ => Nat.sqrt (Nat.sqrt (Nat.sqrt X))) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun N => ⟨N ^ 8, fun X hX => ?_⟩
    rw [Nat.le_sqrt, Nat.le_sqrt, Nat.le_sqrt]
    calc N * N * (N * N) * (N * N * (N * N)) = N ^ 8 := by ring
      _ ≤ X := hX
  filter_upwards [htend.eventually hZev] with X hX d e hd he _hdX _heX
  obtain ⟨hZ0, hZ256, hZc⟩ := hX
  set Z := Nat.sqrt (Nat.sqrt (Nat.sqrt X)) with hZdef
  have hZ8 : Z ^ 8 ≤ X := by
    have a1 := Nat.sqrt_le' X
    have a2 := Nat.sqrt_le' (Nat.sqrt X)
    have a3 := Nat.sqrt_le' (Nat.sqrt (Nat.sqrt X))
    calc Z ^ 8 = ((Z ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((Nat.sqrt (Nat.sqrt X)) ^ 2) ^ 2 := by gcongr
      _ ≤ (Nat.sqrt X) ^ 2 := by gcongr
      _ ≤ X := a1
  have hX8 : X < (Z + 1) ^ 8 := by
    have b1 := Nat.lt_succ_sqrt' X
    have b2 := Nat.lt_succ_sqrt' (Nat.sqrt X)
    have b3 := Nat.lt_succ_sqrt' (Nat.sqrt (Nat.sqrt X))
    calc X < (Nat.sqrt X + 1) ^ 2 := b1
      _ ≤ ((Nat.sqrt (Nat.sqrt X) + 1) ^ 2) ^ 2 := by gcongr; exact b2
      _ ≤ (((Z + 1) ^ 2) ^ 2) ^ 2 := by gcongr; exact b3
      _ = (Z + 1) ^ 8 := by ring
  have hZ1 : 1 ≤ Z := by omega
  have hD : 0 < d * e * (d + e) := by positivity
  have hPi1 : (1 : ℝ) ≤ ∏ q ∈ (d * e * (d + e)).primeFactors, (1 + 3 / (q : ℝ)) := by
    calc (1 : ℝ) = ∏ q ∈ (d * e * (d + e)).primeFactors, (1 : ℝ) := prod_const_one.symm
      _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun q _ => by
          have : (0 : ℝ) ≤ 3 / q := by positivity
          linarith)
  set Pi := ∏ q ∈ (d * e * (d + e)).primeFactors, (1 + 3 / (q : ℝ)) with hPi
  have hlow' : c * Real.log Z ^ 3 ≤ Pi * SS X d e Z := by
    rw [SS_eq]; exact hlow Z hZ0 _ hD
  have hS := SS_pos X d e Z hZ1
  have hZr : (256 : ℝ) ≤ Z := by exact_mod_cast hZ256
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogZ : Real.log 2 ≤ Real.log Z := Real.log_le_log (by norm_num) (by linarith)
  have hXZ : (Z : ℝ) ^ 8 ≤ X := by exact_mod_cast hZ8
  have hX1 : (1 : ℝ) < X := by
    have : (1 : ℝ) < (Z : ℝ) ^ 8 := one_lt_pow₀ (by linarith) (by norm_num)
    linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogXpos : 0 < Real.log X := Real.log_pos hX1
  have hlogX_le : Real.log X ≤ 8 * Real.log 2 + 8 * Real.log Z := by
    have h1 : (X : ℝ) ≤ ((Z : ℝ) + 1) ^ 8 := by exact_mod_cast hX8.le
    have h2 : (Z : ℝ) + 1 ≤ 2 * Z := by linarith
    calc Real.log X ≤ Real.log (((Z : ℝ) + 1) ^ 8) := Real.log_le_log hXpos h1
      _ ≤ Real.log ((2 * (Z : ℝ)) ^ 8) := Real.log_le_log (by positivity) (by gcongr)
      _ = 8 * Real.log 2 + 8 * Real.log Z := by
          rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]; push_cast; ring
  have hL3 : Real.log X ^ 3 ≤ (8 * Real.log 2 + 8 * Real.log Z) ^ 3 :=
    pow_le_pow_left₀ hlogXpos.le hlogX_le 3
  have hL16 : (8 * Real.log 2 + 8 * Real.log Z) ^ 3 ≤ 4096 * Real.log Z ^ 3 := by
    have : 8 * Real.log 2 + 8 * Real.log Z ≤ 16 * Real.log Z := by linarith
    calc (8 * Real.log 2 + 8 * Real.log Z) ^ 3 ≤ (16 * Real.log Z) ^ 3 :=
          pow_le_pow_left₀ (by linarith) this 3
      _ = 4096 * Real.log Z ^ 3 := by ring
  have hl3 : 0 < Real.log X ^ 3 := pow_pos hlogXpos 3
  have hmain : (X : ℝ) / SS X d e Z ≤ 4096 / c * X * Pi / Real.log X ^ 3 := by
    have key : c * Real.log X ^ 3 ≤ 4096 * (Pi * SS X d e Z) := by nlinarith
    rw [div_le_div_iff₀ hS hl3]
    have : (X : ℝ) * (c * Real.log X ^ 3) ≤ X * (4096 * (Pi * SS X d e Z)) :=
      mul_le_mul_of_nonneg_left key hXpos.le
    have e1 : 4096 / c * X * Pi * SS X d e Z * c = X * (4096 * (Pi * SS X d e Z)) := by
      field_simp
    nlinarith
  have herr : (2 * Z + 1 : ℝ) + (Z : ℝ) ^ 6 ≤ X / Real.log X ^ 3 := by
    rw [le_div_iff₀ hl3]
    have hZ6 : (2 * Z + 1 : ℝ) + (Z : ℝ) ^ 6 ≤ 4 * (Z : ℝ) ^ 6 := by
      have h1 : (Z : ℝ) ≤ (Z : ℝ) ^ 6 := by
        have : (1 : ℝ) ≤ Z := by linarith
        calc (Z : ℝ) = (Z : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (Z : ℝ) ^ 6 := pow_le_pow_right₀ this (by norm_num)
      have h2 : (1 : ℝ) ≤ (Z : ℝ) ^ 6 := one_le_pow₀ (by linarith)
      linarith
    have hlz : Real.log X ^ 3 ≤ (Z : ℝ) ^ 2 / 4 := by linarith
    calc ((2 * Z + 1 : ℝ) + (Z : ℝ) ^ 6) * Real.log X ^ 3 ≤ (4 * (Z : ℝ) ^ 6) * ((Z : ℝ) ^ 2 / 4) := by
          apply mul_le_mul hZ6 hlz hl3.le (by positivity)
      _ = (Z : ℝ) ^ 8 := by ring
      _ ≤ X := hXZ
  have hcount := count_le X d e Z hZ1
  have hXl : (X : ℝ) / Real.log X ^ 3 ≤ (X : ℝ) / Real.log X ^ 3 * Pi :=
    le_mul_of_one_le_right (div_nonneg hXpos.le hl3.le) hPi1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc ((((range X).filter (fun p => Nat.Prime p ∧ Nat.Prime (p - d) ∧
        Nat.Prime (p + e))).card : ℕ) : ℝ)
      ≤ (2 * Z + 1 : ℝ) + X / SS X d e Z + (Z : ℝ) ^ 6 := hcount
    _ ≤ X / Real.log X ^ 3 + 4096 / c * X * Pi / Real.log X ^ 3 := by linarith
    _ ≤ X / Real.log X ^ 3 * Pi + 4096 / c * X * Pi / Real.log X ^ 3 := by linarith
    _ = ((4096 / c + 1) * X / Real.log X ^ 3) * Pi := by ring

end OMA.Erdos218H3

theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R2.H3 :=
  OMA.Erdos218H3.H3_proof
