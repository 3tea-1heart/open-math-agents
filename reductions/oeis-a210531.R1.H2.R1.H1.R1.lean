import OMAReductions.R_oeis_a210531_R1_H2_R1

-- Reduction oeis-a210531.R1.H2.R1.H1.R1 of step oeis-a210531.R1.H2.R1.H1
-- Source: https://oeis.org/A210531 (Sun, first conjecture)
-- Credit: @kumagi
-- Statement by @JeremyDevs, parent reductions by @goldjoshua81-dev and @science-prince.
-- The translated family adapts the counting idea of @kumagi in PR #384554.

namespace OMA.R_oeis_a210531_R1_H2_R1_H1_R1
open Finset

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

/-- An exact form of the Stewart test with no ordered prime powers. -/
theorem split_test (M : ℕ) (hm : 0 < M) :
    (∀ p ∈ M.primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q).divisors, d) + 1) ↔
    (∀ a b : ℕ, M = a*b → 1 < b → b.minFac ≤ (∑ d ∈ a.divisors, d) + 1) := by
  have split (p : ℕ) : M =
      (∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q) *
      (∏ q ∈ M.primeFactors.filter (fun q => ¬ q < p), q ^ M.factorization q) := by
    rw [prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hm.ne'
  constructor
  · intro hs a b hab hb
    have ha : 0 < a := Nat.pos_of_mul_pos_right (hab ▸ hm : 0 < a*b)
    have hp := Nat.minFac_prime (show b ≠ 1 by omega)
    have hmem : b.minFac ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (Nat.minFac_dvd _).trans (hab ▸ dvd_mul_left _ _), hm.ne'⟩
    apply le_trans (hs _ hmem)
    apply Nat.add_le_add_right
    apply sum_le_sum_of_subset
    apply Nat.divisors_subset_of_dvd ha.ne'
    have hco : (∏ q ∈ M.primeFactors.filter (· < b.minFac),
        q ^ M.factorization q).Coprime b := by
      apply Nat.Coprime.prod_left
      intro q hq
      obtain ⟨hq, hlt⟩ := mem_filter.mp hq
      have hpr := Nat.prime_of_mem_primeFactors hq
      exact ((hpr.coprime_iff_not_dvd).mpr fun h => hlt.not_ge
        (Nat.minFac_le_of_dvd hpr.two_le h)).pow_left _
    apply hco.dvd_of_dvd_mul_right
    rw [← hab]
    exact ⟨_, split b.minFac⟩
  · intro h p hp
    let a := ∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q
    let b := ∏ q ∈ M.primeFactors.filter (fun q => ¬ q < p), q ^ M.factorization q
    have eq : M = a*b := split p
    have pp := Nat.prime_of_mem_primeFactors hp
    have hpB : p ∣ b := by
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [eq] at hd
      rcases pp.dvd_mul.mp hd with hpa|hpb
      · obtain ⟨q,hq,hdiv⟩ := (pp.prime.dvd_finsetProd_iff _).mp hpa
        obtain ⟨hq, hlt⟩ := mem_filter.mp hq
        have := Nat.le_of_dvd (Nat.prime_of_mem_primeFactors hq).pos (pp.dvd_of_dvd_pow hdiv)
        omega
      · exact hpb
    have hb : 1 < b := pp.two_le.trans (Nat.le_of_dvd
      (Nat.pos_of_mul_pos_left (eq ▸ hm : 0 < a*b)) hpB)
    have hpmin := Nat.minFac_prime (show b ≠ 1 by omega)
    obtain ⟨q,hq,hd⟩ := (hpmin.prime.dvd_finsetProd_iff _).mp (show b.minFac ∣ b from Nat.minFac_dvd b)
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    have he := (Nat.prime_dvd_prime_iff_eq hpmin (Nat.prime_of_mem_primeFactors hq)).mp
      (hpmin.dvd_of_dvd_pow hd)
    exact le_trans (show p ≤ b.minFac by omega) (h a b eq hb)

lemma residue (n k : ℕ) (hn : 3000 < n) (he : n % 4 = 2)
    (hs : (∀ a b : ℕ, n+k^3 = a*b → 1 < b → b.minFac ≤ (∑ d ∈ a.divisors, d) + 1)) : 2 ∣ k ∧ 3 ∣ n+k := by
  have h := hs 1 (n+k^3) (by simp) (by omega)
  have h₁ : (∑ d ∈ (1:ℕ).divisors, d) = 1 := by decide +kernel
  have h₂ := Nat.minFac_prime (show n+k^3 ≠ 1 by omega)
  have hd := Nat.minFac_dvd (n+k^3)
  rw [show (n+k^3).minFac = 2 by have := h₂.two_le; omega] at hd
  have hk : 2 ∣ k := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ k^3 by omega)
  have hk4 : 4 ∣ k^3 := (show 2^2 ∣ k^3 from
    dvd_trans (pow_dvd_pow_of_dvd hk 2) (pow_dvd_pow k (by decide : 2 ≤ 3)))
  obtain ⟨b,hb⟩ := hd
  have h₃ := hs 2 b hb (by omega)
  have h₄ : (∑ d ∈ (2:ℕ).divisors, d) = 3 := by decide +kernel
  have h₅ := Nat.minFac_prime (show b ≠ 1 by omega)
  have h₆ := Nat.minFac_dvd b
  have h₇ : b.minFac = 3 := by
    have := h₅.two_le
    have hu : b.minFac ≤ 4 := by omega
    interval_cases b.minFac <;> first | rfl | omega
  rw [h₇] at h₆
  have hk3 : k^3 % 3 = k % 3 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt k (by decide : 0 < 3)
    interval_cases k%3 <;> decide
  exact ⟨hk, by omega⟩

lemma six_sum {a : ℕ} (ha : 0 < a) (h : 6 ∣ a) :
    2*a ≤ ∑ d ∈ a.divisors, d := by
  obtain ⟨t,rfl⟩ := h
  have hs : ({t,2*t,3*t,6*t} : Finset ℕ) ⊆ (6*t).divisors := by
    intro i hi
    apply Nat.mem_divisors.mpr
    refine ⟨?_,ha.ne'⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact dvd_mul_left _ _
    · exact ⟨3,by ring⟩
    · exact ⟨2,by ring⟩
    · exact dvd_refl _
  apply le_trans _ (sum_le_sum_of_subset (f := fun x : ℕ => x) hs)
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega),
    sum_insert (by simp; omega), sum_singleton]
  omega

/-- Every failure on the admissible progression has a very small left factor. -/
lemma gap_size {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (h6 : 6 ∣ a*b)
    (hgap : (∑ d ∈ a.divisors, d) + 1 < b.minFac) :
    6 ∣ a ∧ ((b.Prime ∧ 2*a^2 < a*b) ∨ (¬b.Prime ∧ 4*a^3 < a*b)) := by
  have h2 : 2 ∣ a := by
    rcases Nat.prime_two.dvd_mul.mp (dvd_trans (by decide : 2 ∣ 6) h6) with h|h
    · exact h
    · have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h
      have := sigma_lower ha
      omega
  have h3 : 3 ∣ a := by
    rcases Nat.prime_three.dvd_mul.mp (dvd_trans (by decide : 3 ∣ 6) h6) with h|h
    · exact h
    · have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h
      have := sigma_lower ha
      omega
  have h : 6 ∣ a := by omega
  have hl := six_sum ha h
  refine ⟨h, ?_⟩
  by_cases hp : b.Prime
  · have := Nat.le_of_dvd (show 0 < b by omega) (Nat.minFac_dvd b)
    left
    refine ⟨hp, ?_⟩
    nlinarith [Nat.mul_lt_mul_of_pos_left (show 2*a < b by omega) ha]
  · right
    refine ⟨hp, ?_⟩
    have ht := Nat.minFac_sq_le_self (by omega : 0 < b) hp
    have hh : 4*a^2 < b := by nlinarith
    nlinarith [Nat.mul_lt_mul_of_pos_left hh ha]

/-- Any divisor with prime factors at most 13 can replace the
power of three once 6 divides M. -/
lemma short_divisor (M D : ℕ) (hm : 0 < M) (h6 : 6 ∣ M)
    (hdiv : D ∣ M) (hu : M ≤ 2*D^2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ 13) : (∀ p ∈ M.primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q).divisors, d) + 1) := by
  apply (split_test M hm).mpr
  intro a b hab hb
  by_contra! hbad
  have ha := Nat.pos_of_mul_pos_right (hab ▸ hm : 0 < a*b)
  have hx := gap_size ha hb (hab ▸ h6 : 6 ∣ a*b) hbad
  have hco : D.Coprime b := by
    by_contra h
    obtain ⟨p,hp,hpd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have h₁ := Nat.minFac_le_of_dvd hp.two_le hpb
    have h₂ := hs p hp hpd
    have h₃ := six_sum ha hx.1
    have h₄ := Nat.le_of_dvd ha hx.1
    omega
  have hl := Nat.le_of_dvd ha (hco.dvd_of_dvd_mul_right (hab ▸ hdiv : D ∣ a*b))
  have h₀ : M ≤ 2*a^2 := by nlinarith [Nat.pow_le_pow_left hl 2]
  rcases hx.2 with h|h
  · omega
  · have h₁ : 2*a^2 ≤ 4*a^3 := by nlinarith [Nat.mul_le_mul_left (a^2) ha]
    omega
/-- A sufficient condition in terms of one smooth divisor. -/
theorem smooth (M s : ℕ) (hm : 0 < M) (hs : 0 < s) (hd : 2*3^s ∣ M)
    (hu : M ≤ 8*(3^s)^2) : (∀ p ∈ M.primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q).divisors, d) + 1) := by
  have h6 : 6 ∣ M := dvd_trans (Nat.mul_dvd_mul_left 2 (dvd_pow_self 3 hs.ne')) hd
  apply short_divisor M (2*3^s) hm h6 hd (by nlinarith)
  intro p hp hpD
  rcases hp.dvd_mul.mp hpD with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
    omega

/-- A collision of translated cubes forces equality in a short interval. -/
lemma short_cube {x y D : ℕ} {s : ℕ} (hD : D = 3^s)
    (hx : 3*(6*x+2) < D) (hy : 3*(6*y+2) < D)
    (h : (6*x+2)^3 % D = (6*y+2)^3 % D) : x = y := by
  suffices aux : ∀ i j : ℕ, i ≤ j → 3*(6*j+2) < D →
      (6*i+2)^3 % D = (6*j+2)^3 % D → i = j by
    rcases le_total x y with hle|hle
    · exact aux x y hle hy h
    · exact (aux y x hle hx h.symm).symm
  intro i j hij hj he
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hij
  let T := 36*i^2 + 36*(i*u) + 24*i + 12*u^2 + 12*u + 4
  have ht : T % 3 = 1 := by unfold T; omega
  have hco : D.Coprime T := by
    rw [hD]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ T)).pow_left s
  have hd : D ∣ 18*u*T := by
    have hring : (6*(i+u)+2)^3 = (6*i+2)^3 + 18*u*T := by unfold T; ring
    rw [hring] at he
    have ht' := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp he
    rwa [Nat.add_sub_cancel_left] at ht'
  have := hco.dvd_of_dvd_mul_right hd
  by_cases hu : u=0
  · omega
  · have := Nat.le_of_dvd (show 0 < 18*u by omega) this
    omega

lemma band_eq {t D x y : ℕ} (ht : 3 ≤ t) (hD : D = 27*t^3)
    (hx : x < t^2) (hy : y < D) :
    let k := 6*x+2
    let n := 2*D*(D+2*y) - k^3
    3*k < D ∧ n+k^3 = 2*D*(D+2*y) ∧ D^2 ≤ n ∧ n ≤ 6*D^2 ∧ k^3 ≤ D^2 := by
  intro k n
  have hk : k ≤ 6*t^2 := by unfold k; omega
  have hd : 3*k < D := by
    have h₁ : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have h₂ : 0 < t^2 := by positivity
    omega
  have hk₃ : k^3 ≤ D^2 := by
    rw [hD]
    calc
      _ ≤ (6*t^2)^3 := Nat.pow_le_pow_left hk _
      _ = 216*t^6 := by ring
      _ ≤ 729*t^6 := by omega
      _ = _ := by ring
  have h₁ : 2*D^2 ≤ 2*D*(D+2*y) := by nlinarith
  have h₂ : 2*D*(D+2*y) ≤ 6*D^2 := by nlinarith
  unfold n
  omega

/-- At scale t^6 there are at least 27 t^5 distinct inputs in this step
with a short witness (in fact, k³ ≤ n). -/
theorem translated_cubes (r : ℕ) (hr : 1 ≤ r) :
    let t := 3^r
    let D := 27*t^3
    ∃ U : Finset ℕ, U.card = 27*t^5 ∧ ∀ n ∈ U,
      3000 < n ∧ n%4 = 2 ∧ n%9 = 1 ∧ D^2 ≤ n ∧ n ≤ 6*D^2 ∧
      ∃ k : ℕ, k < n ∧ k^3 ≤ n ∧ (∀ p ∈ (n+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (n+k^3).primeFactors.filter (· < p), q ^ (n+k^3).factorization q).divisors, d) + 1) := by
  intro t D
  have ht : 3 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hr
  have hD : D = 3^(3+r*3) := by rw [pow_add, pow_mul]; rfl
  have hd : 729 ≤ D := by
    have hh := Nat.pow_le_pow_left ht 3
    unfold D
    omega
  let R := range (t^2) ×ˢ range D
  let F := fun p : ℕ × ℕ => 2*D*(D+2*p.2) - (6*p.1+2)^3
  refine ⟨R.image F, ?_, ?_⟩
  · have inj : Set.InjOn F ↑R := by
      rintro ⟨i,j⟩ hij ⟨x,y⟩ hxy he
      simp only [mem_coe,R,mem_product,mem_range] at hij hxy
      dsimp only [F] at he
      obtain ⟨hi,ei,_⟩ := band_eq ht (show D = 27*t^3 from rfl) hij.1 hij.2
      obtain ⟨hx,ex,_⟩ := band_eq ht (show D = 27*t^3 from rfl) hxy.1 hxy.2
      rw [he] at ei
      have hm : (6*i+2)^3 ≡ (6*x+2)^3 [MOD D] := by
        apply Nat.ModEq.add_left_cancel' (2*D*(D+2*y) - (6*x+2)^3)
        rw [ei,ex]
        have e₁ : D ∣ 2*D*(D+2*j) := dvd_mul_of_dvd_left (dvd_mul_left D 2) _
        have e₂ : D ∣ 2*D*(D+2*y) := dvd_mul_of_dvd_left (dvd_mul_left D 2) _
        exact (Nat.mod_eq_zero_of_dvd e₁).trans (Nat.mod_eq_zero_of_dvd e₂).symm
      have heq := short_cube hD hi hx hm
      subst x
      have := Nat.mul_left_cancel (by omega : 0 < 2*D) (ei.symm.trans ex)
      exact Prod.ext rfl (by dsimp; omega)
    rw [card_image_iff.mpr inj]
    simp only [R,card_product,card_range,D]
    ring
  intro n hn
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hn
  simp only [R,mem_product,mem_range] at hij
  dsimp only [F]
  obtain ⟨hi,ei,hl,hu,hkc⟩ := band_eq ht (show D = 27*t^3 from rfl) hij.1 hij.2
  have hbig : 3000 < D^2 := by nlinarith
  have hodd : Odd D := hD.symm ▸ (show Odd (3^(3+r*3)) from Odd.pow (by decide : Odd 3))
  have hmo : (2*D*(D+2*j))%4=2 := by
    obtain ⟨z,hz⟩ := hodd.mul (hodd.add_even (even_two_mul j))
    rw [mul_assoc,hz]
    omega
  have hke : 4 ∣ (6*i+2)^3 :=
    dvd_trans (pow_dvd_pow_of_dvd (by omega : 2 ∣ 6*i+2) 2)
      (pow_dvd_pow _ (by decide : 2 ≤ 3))
  have hmod : (6*i+2)^3 % 9 = 8 := by
    rw [show (6*i+2)^3 = 9*(24*i^3+24*i^2+8*i)+8 by ring]
    omega
  have hd9 : 9 ∣ D := by unfold D; omega
  have h9 : 9 ∣ 2*D*(D+2*j) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd9 2) _
  refine ⟨by omega,by omega,by omega,hl,hu,6*i+2,?_,?_,?_⟩
  · have := Nat.le_self_pow (by decide : 2 ≠ 0) D
    omega
  · exact hkc.trans hl
  · rw [ei]
    apply smooth _ (3+r*3) (by positivity) (by omega)
    · rw [← hD]; exact dvd_mul_right _ _
    · rw [← hD]; nlinarith [hij.2]

lemma short_five {x y D : ℕ} {s : ℕ} (hD : D = 3*5^s)
    (hx : 3*(30*x+2) < D) (hy : 3*(30*y+2) < D)
    (h : (30*x+2)^3 % D = (30*y+2)^3 % D) : x = y := by
  suffices aux : ∀ i j : ℕ, i ≤ j → 3*(30*j+2) < D →
      (30*i+2)^3 % D = (30*j+2)^3 % D → i = j by
    rcases le_total x y with hle|hle
    · exact aux x y hle hy h
    · exact (aux y x hle hx h.symm).symm
  intro i j hij hj he
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hij
  let T := 900*i^2 + 900*(i*u) + 120*i + 300*u^2 + 60*u + 4
  have ht : T % 3 = 1 ∧ T % 5 = 4 := by unfold T; omega
  have hco : D.Coprime T := by
    rw [hD]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ T)).mul_left
      (((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by omega : ¬ 5 ∣ T)).pow_left s)
  have hd : D ∣ 90*u*T := by
    have hring : (30*(i+u)+2)^3 = (30*i+2)^3 + 90*u*T := by unfold T; ring
    rw [hring] at he
    have ht' := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp he
    rwa [Nat.add_sub_cancel_left] at ht'
  have := hco.dvd_of_dvd_mul_right hd
  by_cases hu : u=0
  · omega
  · have := Nat.le_of_dvd (show 0 < 90*u by omega) this
    omega

lemma five_band {t D x y : ℕ} (ht : 3 ≤ t) (hD : D = 375*t^3)
    (hx : x < t^2) (hy : y < 125*t^3) :
    let k := 30*x+2
    let n := 2*D*(D+2*(3*y+1)) - k^3
    3*k < D ∧ n+k^3 = 2*D*(D+2*(3*y+1)) ∧ D^2 ≤ n ∧ n ≤ 6*D^2 ∧ k^3 ≤ D^2 := by
  intro k n
  have hk : k ≤ 30*t^2 := by unfold k; omega
  have hd : 3*k < D := by
    have h₁ : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have h₂ : 0 < t^2 := by positivity
    omega
  have hk₃ : k^3 ≤ D^2 := by
    rw [hD]
    calc
      _ ≤ (30*t^2)^3 := Nat.pow_le_pow_left hk _
      _ = 27000*t^6 := by ring
      _ ≤ 140625*t^6 := by omega
      _ = _ := by ring
  have hy' : 3*y+1 < D := by omega
  have h₁ : 2*D^2 ≤ 2*D*(D+2*(3*y+1)) := by nlinarith
  have h₂ : 2*D*(D+2*(3*y+1)) ≤ 6*D^2 := by nlinarith [Nat.mul_le_mul_left D hy'.le]
  unfold n
  omega

/-- An independent family of the same exponent in the other mod-9 class.
Here 3 divides the translated value exactly once. -/
theorem translated_five (r : ℕ) (hr : 1 ≤ r) :
    let t := 5^r
    let D := 375*t^3
    ∃ U : Finset ℕ, U.card = 125*t^5 ∧ ∀ n ∈ U,
      3000 < n ∧ n%4 = 2 ∧ ¬ (n%9=0 ∨ n%9=1 ∨ n%9=8) ∧ D^2 ≤ n ∧ n ≤ 6*D^2 ∧
      ∃ k : ℕ, k < n ∧ k^3 ≤ n ∧ (∀ p ∈ (n+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (n+k^3).primeFactors.filter (· < p), q ^ (n+k^3).factorization q).divisors, d) + 1) := by
  intro t D
  have ht : 3 ≤ t := le_trans (by decide : 3 ≤ 5^1) (Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) hr)
  have hD : D = 3*5^(3+r*3) := by rw [pow_add, pow_mul, ← mul_assoc]; rfl
  have hd : 729 ≤ D := by
    have hh := Nat.pow_le_pow_left ht 3
    unfold D
    omega
  let R := range (t^2) ×ˢ range (125*t^3)
  let F := fun p : ℕ × ℕ => 2*D*(D+2*(3*p.2+1)) - (30*p.1+2)^3
  refine ⟨R.image F, ?_, ?_⟩
  · have inj : Set.InjOn F ↑R := by
      rintro ⟨i,j⟩ hij ⟨x,y⟩ hxy he
      simp only [mem_coe,R,mem_product,mem_range] at hij hxy
      dsimp only [F] at he
      obtain ⟨hi,ei,_⟩ := five_band ht (show D = 375*t^3 from rfl) hij.1 hij.2
      obtain ⟨hx,ex,_⟩ := five_band ht (show D = 375*t^3 from rfl) hxy.1 hxy.2
      rw [he] at ei
      have hm : (30*i+2)^3 ≡ (30*x+2)^3 [MOD D] := by
        apply Nat.ModEq.add_left_cancel' (2*D*(D+2*(3*y+1)) - (30*x+2)^3)
        rw [ei,ex]
        have e₁ : D ∣ 2*D*(D+2*(3*j+1)) := dvd_mul_of_dvd_left (dvd_mul_left D 2) _
        have e₂ : D ∣ 2*D*(D+2*(3*y+1)) := dvd_mul_of_dvd_left (dvd_mul_left D 2) _
        exact (Nat.mod_eq_zero_of_dvd e₁).trans (Nat.mod_eq_zero_of_dvd e₂).symm
      have heq := short_five hD hi hx hm
      subst x
      have := Nat.mul_left_cancel (by omega : 0 < 2*D) (ei.symm.trans ex)
      exact Prod.ext rfl (by dsimp; omega)
    rw [card_image_iff.mpr inj]
    simp only [R,card_product,card_range]
    ring
  intro n hn
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hn
  simp only [R,mem_product,mem_range] at hij
  dsimp only [F]
  obtain ⟨hi,ei,hl,hu,hkc⟩ := five_band ht (show D = 375*t^3 from rfl) hij.1 hij.2
  have hbig : 3000 < D^2 := by nlinarith
  have hodd : Odd D := by
    rw [hD]
    exact (by decide : Odd 3).mul (Odd.pow (by decide : Odd 5))
  have hmo : (2*D*(D+2*(3*j+1)))%4=2 := by
    obtain ⟨z,hz⟩ := hodd.mul (hodd.add_even (even_two_mul (3*j+1)))
    rw [mul_assoc,hz]
    omega
  have hke : 4 ∣ (30*i+2)^3 :=
    dvd_trans (pow_dvd_pow_of_dvd (by omega : 2 ∣ 30*i+2) 2)
      (pow_dvd_pow _ (by decide : 2 ≤ 3))
  have h3 : 3 ∣ D := by rw [hD]; exact dvd_mul_right _ _
  have h9 : ¬ 9 ∣ 2*D*(D+2*(3*j+1)) := by
    have hp : ¬ 3 ∣ 5^(3+r*3) := fun h =>
      (by decide : ¬ 3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow h)
    have hh : ¬ 3 ∣ D+2*(3*j+1) := by omega
    have hq : ¬ 3 ∣ 5^(3+r*3)*(D+2*(3*j+1)) :=
      fun h => (Nat.prime_three.dvd_mul.mp h).elim hp hh
    have he : 2*D*(D+2*(3*j+1)) = 6*(5^(3+r*3)*(D+2*(3*j+1))) := by rw [hD]; ring
    omega
  have hmod : (30*i+2)^3 % 9 = 8 := by
    rw [show (30*i+2)^3 = 9*(3000*i^3+600*i^2+40*i)+8 by ring]
    omega
  have h3m : 3 ∣ 2*D*(D+2*(3*j+1)) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 2) _
  refine ⟨by omega,by omega,by omega,hl,hu,30*i+2,?_,?_,?_⟩
  · have := Nat.le_self_pow (by decide : 2 ≠ 0) D
    omega
  · exact hkc.trans hl
  · rw [ei]
    apply short_divisor _ (2*D) (by positivity)
    · exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 2 h3) _
    · exact dvd_mul_right _ _
    · have h' : 3*j+1 < D := by unfold D; omega
      nlinarith [Nat.mul_le_mul_left D h'.le]
    · intro p hp hpD
      rw [hD] at hpD
      rcases hp.dvd_mul.mp hpD with h|h
      · exact le_trans (Nat.le_of_dvd (by decide : 0 < 2) h) (by decide)
      rcases hp.dvd_mul.mp h with h|h
      · exact le_trans (Nat.le_of_dvd (by decide : 0 < 3) h) (by decide)
      exact le_trans (Nat.le_of_dvd (by decide : 0 < 5) (hp.dvd_of_dvd_pow h)) (by decide)

lemma six_of (n k : ℕ) (he : n%4=2) (hk : 2 ∣ k) (h3 : 3 ∣ n+k) : 6 ∣ n+k^3 := by
  have hk3 : k^3 % 3 = k % 3 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt k (by decide : 0 < 3)
    interval_cases k%3 <;> decide
  have : 2 ∣ k^3 := dvd_pow hk (by decide)
  omega

/-- The compulsory congruence, the first small factor, and two
strictly truncated tests are together necessary and sufficient. -/
theorem sift_iff (n k : ℕ) (hn : 3000 < n) (he : n%4=2) :
    (∀ p ∈ (n+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (n+k^3).primeFactors.filter (· < p), q ^ (n+k^3).factorization q).divisors, d) + 1) ↔
      (2 ∣ k ∧ 3 ∣ n+k ∧ ((n+k^3)/6).minFac ≤ 13) ∧
      (∀ a b : ℕ, 6 ∣ a → 6 < a → n+k^3 = a*b → 4*a^3 < n+k^3 →
        ¬b.Prime → b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      ¬ (∃ a b : ℕ, 6 ∣ a ∧ 6 < a ∧ n+k^3 = a*b ∧ 2*a^2 < n+k^3 ∧
        b.Prime ∧ (∑ d ∈ a.divisors, d)+1 < b) := by
  rw [split_test _ (by omega)]
  have hsum : (∑ d ∈ (6:ℕ).divisors, d) + 1 = 13 := by decide +kernel
  constructor
  · intro hs
    have hr := residue n k hn he hs
    have hd := six_of n k he hr.1 hr.2
    refine ⟨⟨hr.1,hr.2,?_⟩,?_,?_⟩
    · rw [← hsum]
      exact hs 6 _ (Nat.mul_div_cancel' hd).symm (by omega)
    · intro a b _ ha eq hsize hcomp
      apply hs a b eq
      by_contra! hb
      have : a*b ≤ a := by nlinarith
      have : a ≤ 4*a^3 := by
        have := Nat.le_self_pow (by decide : 3 ≠ 0) a
        omega
      omega
    · rintro ⟨a,b,_,_,eq,_,hp,hbad⟩
      have hu := hs a b eq hp.one_lt
      rw [hp.minFac_eq] at hu
      omega
  · rintro ⟨⟨hk,h3,hmin⟩,hc,hp⟩ a b eq hb
    by_contra! hg
    have hd := six_of n k he hk h3
    have ha : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*b by omega)
    obtain ⟨hd₁,hsize⟩ := gap_size ha hb (eq ▸ hd : 6 ∣ a*b) hg
    have hlarge : 6 < a := by
      have := Nat.le_of_dvd ha hd₁
      by_contra! hsmall
      have heq : a = 6 := by omega
      subst a
      rw [eq,Nat.mul_div_cancel_left _ (by decide : 0 < 6)] at hmin
      omega
    rcases hsize with ⟨h,hlt⟩|⟨h,hlt⟩
    · rw [h.minFac_eq] at hg
      exact hp ⟨a,b,hd₁,hlarge,eq,by omega,h,hg⟩
    · exact hg.not_ge (hc a b hd₁ hlarge eq (by omega) h)

lemma composite_part (n k : ℕ) (_hn : 3000 < n) :
    ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 4*a^3 < n+k^3 ∧ ¬ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < ((n+k^3)/a).minFac) = ∅ ↔
    (∀ a b : ℕ, 6 ∣ a → 6 < a → n+k^3 = a*b → 4*a^3 < n+k^3 →
        ¬b.Prime → b.minFac ≤ (∑ d ∈ a.divisors, d)+1) := by
  constructor
  · intro he a b hd ha hab hlt hcomp
    by_contra! hbad
    have hdiv : (n+k^3)/a = b := by
      rw [hab,Nat.mul_div_cancel_left _ (by omega)]
    apply notMem_empty a
    rw [← he]
    apply mem_filter.mpr
    rw [hdiv]
    exact ⟨Nat.mem_divisors.mpr ⟨⟨_,hab⟩,by omega⟩,hd,ha,hlt,hcomp,hbad⟩
  · intro h
    apply eq_empty_of_forall_notMem
    intro a hmem
    obtain ⟨hd,hm,ha,hlt,hp,hb⟩ := mem_filter.mp hmem
    exact hb.not_ge (h a _ hm ha (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm hlt hp)

lemma prime_part (n k : ℕ) (_hn : 3000 < n) :
    ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 2*a^2 < n+k^3 ∧ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < (n+k^3)/a).Nonempty ↔
    (∃ a b : ℕ, 6 ∣ a ∧ 6 < a ∧ n+k^3 = a*b ∧ 2*a^2 < n+k^3 ∧
        b.Prime ∧ (∑ d ∈ a.divisors, d)+1 < b) := by
  constructor
  · rintro ⟨a,hmem⟩
    obtain ⟨hd,hm,ha,hlt,hp,hb⟩ := mem_filter.mp hmem
    exact ⟨a,_,hm,ha,(Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm,hlt,hp,hb⟩
  · rintro ⟨a,b,hm,ha,hab,hlt,hp,hb⟩
    have hdiv : (n+k^3)/a = b := by
      rw [hab,Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨a,mem_filter.mpr ?_⟩
    rw [hdiv]
    exact ⟨Nat.mem_divisors.mpr ⟨⟨_,hab⟩,by omega⟩,hm,ha,hlt,hp,hb⟩

/-- The large prime obstruction cannot be counted twice. -/
lemma unique_prime (n k : ℕ) :
    ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 2*a^2 < n+k^3 ∧ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < (n+k^3)/a).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha c hc
  obtain ⟨ha,_,ha',hla,hp,_⟩ := mem_filter.mp ha
  obtain ⟨hc,_,hc',hlc,hq,_⟩ := mem_filter.mp hc
  let M := n+k^3
  let p := M/a
  let q := M/c
  have ep : a*p=M := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
  have eq : c*q=M := Nat.mul_div_cancel' (Nat.mem_divisors.mp hc).1
  suffices h : p=q by
    rw [h] at ep
    exact Nat.mul_right_cancel hq.pos (ep.trans eq.symm)
  by_contra hne
  have cp := (Nat.coprime_primes hp hq).mpr hne
  have hp' : p ∣ c := cp.dvd_of_dvd_mul_right (eq.symm ▸ (show p ∣ M from ⟨a,by rw [mul_comm,ep]⟩) : p ∣ c*q)
  have hq' : q ∣ a := cp.symm.dvd_of_dvd_mul_right (ep.symm ▸ (show q ∣ M from ⟨c,by rw [mul_comm,eq]⟩) : q ∣ a*p)
  have h1 := Nat.le_of_dvd (by omega : 0 < c) hp'
  have h2 := Nat.le_of_dvd (by omega : 0 < a) hq'
  change 2*a^2 < M at hla
  change 2*c^2 < M at hlc
  nlinarith

/-- The sieve inequality is exact, including when no candidate survives. -/
theorem count_iff (n : ℕ) (hn : 3000 < n) (he : n%4=2)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k : ℕ, P k ↔ (2 ∣ k ∧ 3 ∣ n+k ∧ ((n+k^3)/6).minFac ≤ 13)) :
    (∃ k : ℕ, k < n ∧ (∀ p ∈ (n+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (n+k^3).primeFactors.filter (· < p), q ^ (n+k^3).factorization q).divisors, d) + 1)) ↔
    let S := (range n).filter fun k => P k ∧
      ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 4*a^3 < n+k^3 ∧ ¬ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < ((n+k^3)/a).minFac) = ∅
    (∑ k ∈ S, ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 2*a^2 < n+k^3 ∧ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < (n+k^3)/a).card) < S.card := by
  let S := (range n).filter fun k => P k ∧
      ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 4*a^3 < n+k^3 ∧ ¬ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < ((n+k^3)/a).minFac) = ∅
  let B := fun k : ℕ => ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 2*a^2 < n+k^3 ∧ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < (n+k^3)/a)
  have mem (k : ℕ) : k ∈ S ↔ k < n ∧ (2 ∣ k ∧ 3 ∣ n+k ∧ ((n+k^3)/6).minFac ≤ 13) ∧
      (∀ a b : ℕ, 6 ∣ a → 6 < a → n+k^3 = a*b → 4*a^3 < n+k^3 →
        ¬b.Prime → b.minFac ≤ (∑ d ∈ a.divisors, d)+1) := by
    simp only [S,mem_filter,mem_range,hP k,composite_part n k hn]
  have pos (k : ℕ) : 0 < (B k).card ↔ (∃ a b : ℕ, 6 ∣ a ∧ 6 < a ∧ n+k^3 = a*b ∧ 2*a^2 < n+k^3 ∧
        b.Prime ∧ (∑ d ∈ a.divisors, d)+1 < b) :=
    card_pos.trans (prime_part n k hn)
  change _ ↔ (∑ k ∈ S, (B k).card) < S.card
  have heq : (∑ _k ∈ S, (1:ℕ)) = S.card := by simp
  rw [← heq]
  constructor
  · rintro ⟨k,hk,hw⟩
    obtain ⟨hr,hc,hp⟩ := (sift_iff n k hn he).mp hw
    apply sum_lt_sum (fun i _ => unique_prime n i)
    refine ⟨k,(mem k).mpr ⟨hk,hr,hc⟩,?_⟩
    change (B k).card < 1
    exact Nat.lt_one_iff.mpr (Nat.eq_zero_of_not_pos (mt (pos k).mp hp))
  · intro h
    by_contra hno
    apply h.not_ge
    apply sum_le_sum
    intro k hk
    obtain ⟨hl,hr,hc⟩ := (mem k).mp hk
    apply (pos k).mpr
    by_contra hp
    exact hno ⟨k,hl,(sift_iff n k hn he).mpr ⟨hr,hc,hp⟩⟩

lemma nine (n k : ℕ) (h : 3 ∣ n+k) :
    9 ∣ n+k^3 ↔ (n%9=0 ∨ n%9=1 ∨ n%9=8) := by
  have hk : k ^ 3 % 9 = (k%9)^3 % 9 := Nat.pow_mod _ _ _
  have := Nat.mod_lt k (by decide : 0 < 9)
  have hh : 3 ∣ n+k%9 := by omega
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hk]
  interval_cases k%9 <;> norm_num <;> omega

lemma first_sieve (n : ℕ) (he : n%4=2) (h : (n%9=0 ∨ n%9=1 ∨ n%9=8)) :
    ∀ k : ℕ, (2 ∣ k ∧ 3 ∣ n+k) ↔ (2 ∣ k ∧ 3 ∣ n+k ∧ ((n+k^3)/6).minFac ≤ 13) := by
  intro k
  refine ⟨fun ⟨hk,hr⟩ => ⟨hk,hr,?_⟩,fun hk => ⟨hk.1,hk.2.1⟩⟩
  have h9 := (nine n k hr).mpr h
  have h6 := six_of n k he hk hr
  exact le_trans (Nat.minFac_le_of_dvd (by decide : 2 ≤ 3)
    (by omega : 3 ∣ (n+k^3)/6)) (by decide)

lemma second_sieve (n : ℕ) (hn : 3000 < n) (he : n%4=2) (h : ¬ (n%9=0 ∨ n%9=1 ∨ n%9=8)) :
    ∀ k : ℕ, (2 ∣ k ∧ 3 ∣ n+k ∧
        (5 ∣ n+k^3 ∨ 7 ∣ n+k^3 ∨ 11 ∣ n+k^3 ∨ 13 ∣ n+k^3)) ↔ (2 ∣ k ∧ 3 ∣ n+k ∧ ((n+k^3)/6).minFac ≤ 13) := by
  intro k
  constructor
  · rintro ⟨hk,hr,hp⟩
    have h6 := six_of n k he hk hr
    refine ⟨hk,hr,?_⟩
    rcases hp with hp|hp|hp|hp
    · exact le_trans (Nat.minFac_le_of_dvd (by decide : 2 ≤ 5)
        (by omega : 5 ∣ (n+k^3)/6)) (by decide)
    · exact le_trans (Nat.minFac_le_of_dvd (by decide : 2 ≤ 7)
        (by omega : 7 ∣ (n+k^3)/6)) (by decide)
    · exact le_trans (Nat.minFac_le_of_dvd (by decide : 2 ≤ 11)
        (by omega : 11 ∣ (n+k^3)/6)) (by decide)
    · exact Nat.minFac_le_of_dvd (by decide : 2 ≤ 13) (by omega)
  · rintro ⟨hk,hr,hp⟩
    have h6 := six_of n k he hk hr
    have h9 := mt (nine n k hr).mp h
    have hk4 : 4 ∣ k^3 := dvd_trans (pow_dvd_pow_of_dvd hk 2)
      (pow_dvd_pow k (by decide : 2 ≤ 3))
    let p := ((n+k^3)/6).minFac
    have hpr : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ (n+k^3)/6 := Nat.minFac_dvd _
    have hl : p ≤ 13 := hp
    have hsmall : ∀ i : Fin 14, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨
        i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide +kernel
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 :=
      hsmall ⟨p,by omega⟩ hpr
    refine ⟨hk,hr,?_⟩
    rcases hcases with hh|hh|hh|hh|hh|hh <;> rw [hh] at hpd <;> omega

/- In the two complementary classes, 9 respectively does and does not
divide the shifted cube on the compulsory progression. In the latter
case the next small prime forces a further union of four congruences.
Both questions exclude all inputs already handled by short_divisor. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n%4=2 → (n%9=0 ∨ n%9=1 ∨ n%9=8) →
    (∀ k D : ℕ, k < n → 6 ∣ n+k^3 → D ∣ n+k^3 →
      (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 13) → 2*D^2 < n+k^3) →
    let S := (range n).filter fun k => (2 ∣ k ∧ 3 ∣ n+k) ∧
      ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 4*a^3 < n+k^3 ∧ ¬ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < ((n+k^3)/a).minFac) = ∅
    (∑ k ∈ S, ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 2*a^2 < n+k^3 ∧ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < (n+k^3)/a).card) < S.card

def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → n%4=2 → ¬ (n%9=0 ∨ n%9=1 ∨ n%9=8) →
    (∀ k D : ℕ, k < n → 6 ∣ n+k^3 → D ∣ n+k^3 →
      (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 13) → 2*D^2 < n+k^3) →
    let S := (range n).filter fun k => (2 ∣ k ∧ 3 ∣ n+k ∧
        (5 ∣ n+k^3 ∨ 7 ∣ n+k^3 ∨ 11 ∣ n+k^3 ∨ 13 ∣ n+k^3)) ∧
      ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 4*a^3 < n+k^3 ∧ ¬ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < ((n+k^3)/a).minFac) = ∅
    (∑ k ∈ S, ((n+k^3).divisors.filter fun a =>
        6 ∣ a ∧ 6 < a ∧ 2*a^2 < n+k^3 ∧ ((n+k^3)/a).Prime ∧
        (∑ d ∈ a.divisors, d)+1 < (n+k^3)/a).card) < S.card

theorem main : H1 → H2 → OMA.R_oeis_a210531_R1_H2_R1.H1 := by
  intro h₁ h₂ n hn he
  by_cases hs : (∀ k D : ℕ, k < n → 6 ∣ n+k^3 → D ∣ n+k^3 →
      (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 13) → 2*D^2 < n+k^3)
  · by_cases h : (n%9=0 ∨ n%9=1 ∨ n%9=8)
    · exact (count_iff n hn he (fun k => (2 ∣ k ∧ 3 ∣ n+k))
        (first_sieve n he h)).mpr (h₁ n hn he h hs)
    · exact (count_iff n hn he (fun k => (2 ∣ k ∧ 3 ∣ n+k ∧
        (5 ∣ n+k^3 ∨ 7 ∣ n+k^3 ∨ 11 ∣ n+k^3 ∨ 13 ∣ n+k^3)))
        (second_sieve n hn he h)).mpr (h₂ n hn he h hs)
  · push Not at hs
    obtain ⟨k,D,hk,h6,hd,hp,hu⟩ := hs
    exact ⟨k,hk,short_divisor _ D (by omega) h6 hd hu hp⟩

theorem converse (h : OMA.R_oeis_a210531_R1_H2_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n hn he hr _
    exact (count_iff n hn he (fun k => (2 ∣ k ∧ 3 ∣ n+k))
      (first_sieve n he hr)).mp (h n hn he)
  · intro n hn he hr _
    exact (count_iff n hn he (fun k => (2 ∣ k ∧ 3 ∣ n+k ∧
        (5 ∣ n+k^3 ∨ 7 ∣ n+k^3 ∨ 11 ∣ n+k^3 ∨ 13 ∣ n+k^3)))
      (second_sieve n hn he hr)).mp (h n hn he)

end OMA.R_oeis_a210531_R1_H2_R1_H1_R1
