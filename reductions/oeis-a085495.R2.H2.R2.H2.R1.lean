import OMAReductions.R_oeis_a085495_R2_H2_R2

-- Reduction oeis-a085495.R2.H2.R2.H2.R1 of step oeis-a085495.R2.H2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a085495_R2_H2_R2_H2_R1

open Matrix

/-- Rational signed permutation matrices, indexed by a sign and a column in every row. -/
private lemma signed_order (n : ℕ) :
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ Nat.card K = 2^n * n.factorial := by
  let U := (Fin n → Bool) × Equiv.Perm (Fin n)
  let m : U → Matrix (Fin n) (Fin n) ℚ :=
    fun a => Matrix.of fun i j => if a.2 i = j then (if a.1 i then -1 else 1) else 0
  let e : U := (fun _ => false, 1)
  let op : U → U → U := fun a b => (fun i => xor (a.1 i) (b.1 (a.2 i)), b.2 * a.2)
  let inv : U → U := fun a => (fun i => a.1 (a.2⁻¹ i), a.2⁻¹)
  have hm (a b : U) : m a * m b = m (op a b) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (a.2 i)]
    · simp only [m, op, Matrix.of_apply, Equiv.Perm.mul_apply, ↓reduceIte]
      by_cases h : b.2 (a.2 i) = j
      · rcases Bool.eq_false_or_eq_true (a.1 i) with ha|ha <;>
          rcases Bool.eq_false_or_eq_true (b.1 (a.2 i)) with hb|hb <;>
          norm_num [h, ha, hb]
      · simp [h]
    · intro k _ hk
      simp [m, Ne.symm hk]
    · simp
  have he : m e = 1 := by ext i j; simp [m, e, Matrix.one_apply]
  have hi (a : U) : op a (inv a) = e := by
    apply Prod.ext
    · funext i
      simp [op, inv, e]
    · simp [op, inv, e]
  have hj (a : U) : op (inv a) a = e := by
    apply Prod.ext
    · funext i
      simp [op, inv, e]
    · simp [op, inv, e]
  let f : U → GL (Fin n) ℚ := fun a =>
    ⟨m a, m (inv a), by rw [hm, hi, he], by rw [hm, hj, he]⟩
  have inj : Function.Injective f := by
    intro a b h
    have hh : m a = m b := congrArg Units.val h
    have hp (i : Fin n) : a.2 i = b.2 i := by
      by_contra hn
      have h' := congrFun (congrFun hh i) (a.2 i)
      cases ha : a.1 i <;> norm_num [m, Ne.symm hn, ha] at h'
    apply Prod.ext
    · funext i
      have h' := congrFun (congrFun hh i) (b.2 i)
      cases ha : a.1 i <;> cases hb : b.1 i <;> norm_num [m, hp, ha, hb] at h' <;> rfl
    · exact Equiv.ext hp
  let K : Subgroup (GL (Fin n) ℚ) := {
    carrier := Set.range f
    one_mem' := ⟨e, Units.ext he⟩
    mul_mem' := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨op a b, Units.ext (hm a b).symm⟩
    inv_mem' := by
      rintro _ ⟨a,rfl⟩
      exact ⟨inv a, Units.ext rfl⟩ }
  have eqv : U ≃ K := Equiv.ofInjective f inj
  refine ⟨K, Finite.of_surjective _ eqv.surjective, ?_⟩
  rw [← Nat.card_congr eqv]
  simp [U, Nat.card_eq_fintype_card, Fintype.card_perm]

private lemma odd_bound (m : ℕ) (h : ¬ 2 ∣ m) :
    m = 1 ∨ m = 3 ∨ 2*m ≤ m.totient^2 := by
  induction m using Nat.recOnPrimePow with
  | zero => simp
  | one => exact .inl rfl
  | prime_pow_mul a p n hp hpa hn ih =>
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact h (dvd_mul_of_dvd_left (dvd_pow_self 2 hn.ne') _)
    have ha := ih fun h2 => h (dvd_mul_of_dvd_right h2 _)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hphi : (p^n * a).totient = (p^n).totient * a.totient :=
      Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpa).pow_left n)
    have hpa' : a ≤ a.totient^2 := by
      rcases ha with rfl|rfl|hh
      · decide
      · decide
      · omega
    rcases (show p^n = 3 ∨ 2*p^n ≤ (p^n).totient^2 from by
      rw [Nat.totient_prime_pow hp hn]
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Nat.succ_sub_one, pow_succ]
      by_cases hl : l = 0
      · subst l
        simp only [pow_zero, one_mul]
        by_cases h3 : p = 3
        · exact Or.inl h3
        right
        have : p = (p-1)+1 := by omega
        have : 3 ≤ p-1 := by omega
        nlinarith
      · right
        have hle : 2 ≤ p^l := by
          obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
          rw [pow_succ]
          have : 0 < p^j := by positivity
          nlinarith
        have hp' : p ≤ (p-1)^2 := by
          have : p = (p-1)+1 := by omega
          nlinarith
        rw [mul_pow]
        calc
          _ = 2*p^l*p := by ring
          _ ≤ _ := Nat.mul_le_mul (by nlinarith) hp') with h3|hh
    · rw [hphi, h3, mul_pow, show Nat.totient 3 = 2 by decide]
      rcases ha with rfl|rfl|hh
      · simp
      · have hv := dvd_pow_self p hn.ne'
        rw [h3] at hv
        exact (hpa hv).elim
      · omega
    · right; right
      rw [hphi, mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul hh hpa'

private lemma totient_bound {d m : ℕ} (hd : 12 ≤ d) (h : m.totient ≤ d) : m ≤ d^2 := by
  by_cases hm : m ≤ 6
  · nlinarith
  refine le_trans ?_ (Nat.pow_le_pow_left h 2)
  clear h hd
  obtain ⟨n, a, hpa, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m ≠ 0 by omega) 2 (by decide)
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero, one_mul] at hm ⊢
    rcases odd_bound a hpa with ha|ha|ha <;> omega
  have hp := Nat.prime_two
  rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpa).pow_left n), mul_pow,
    Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hn), show 2-1 = 1 by decide, mul_one]
  have hh : 2^n = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  rcases odd_bound a hpa with ha|ha|ha
  · subst a
    simp only [mul_one, Nat.totient_one, one_pow] at hm ⊢
    have : 3 ≤ 2^(n-1) := by omega
    nlinarith
  · subst a
    rw [show Nat.totient 3 = 2 by decide]
    have : 2 ≤ 2^(n-1) := by omega
    nlinarith
  · rw [hh, mul_assoc]
    exact Nat.mul_le_mul (by nlinarith) ha

/-- Adding another block multiplies the candidate order by a*(k+1).
The binomial factor in the comparison group absorbs both the excess c
and the new block permutation factor. -/
private lemma amplify {d a c k₀ : ℕ} (hd : 0 < d)
    (ha : a ≤ 2^d * d.factorial * c)
    (hb : 2 * a^k₀ * k₀.factorial ≤ 2^(d*k₀) * (d*k₀).factorial)
    (hc : d*c ≤ (d*k₀+d).choose (d-1))
    {k : ℕ} (hk : k₀ ≤ k) :
    2 * a^k * k.factorial ≤ 2^(d*k) * (d*k).factorial := by
  induction k, hk using Nat.le_induction with
  | base => exact hb
  | succ k hk ih =>
    have hstep : c*(k+1) ≤ (d*k+d).choose d := by
      apply Nat.le_of_mul_le_mul_right _ hd
      have h := Nat.choose_succ_right_eq (d*k+d) (d-1)
      rw [Nat.sub_add_cancel hd] at h
      rw [h, show c*(k+1)*d = d*c*(k+1) by ring]
      exact Nat.mul_le_mul
        (hc.trans (Nat.choose_le_choose _ (Nat.add_le_add_right (Nat.mul_le_mul_left d hk) d)))
        (by have h1 := Nat.mul_le_mul_right k hd; omega)
    rw [Nat.mul_succ, pow_add 2 (d*k) d, ← Nat.add_choose_mul_factorial_mul_factorial (d*k) d]
    calc
      _ = 2 * a^k * k.factorial * a * (k+1) := by rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ 2^(d*k) * (d*k).factorial * (2^d * d.factorial * c) * (k+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul ih ha)
      _ = 2^(d*k) * 2^d * ((c*(k+1)) * (d*k).factorial * d.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep))

private lemma large_estimate (d : ℕ) (hd : 12 ≤ d) : 2*d^2*(d+1) ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ]
    calc
      _ ≤ 2*d^2*(d+1)*2 := by
        have h1 : (d+1)*(d+2) ≤ 2*d^2 := by nlinarith
        nlinarith [Nat.mul_le_mul_left (2*(d+1)) h1]
      _ ≤ _ := Nat.mul_le_mul_right 2 ih

private lemma blocks_large {d k a : ℕ} (hd : 12 ≤ d) (hk : 0 < k)
    (ha : a ≤ d^2 * (d+1).factorial) :
    2 * a^k * k.factorial ≤ 2^(d*k) * (d*k).factorial := by
  have hb : 2*a ≤ 2^d * d.factorial := by
    refine (Nat.mul_le_mul_left 2 ha).trans ?_
    rw [Nat.factorial_succ]
    calc
      _ = (2*d^2*(d+1))*d.factorial := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (large_estimate d hd)
  apply amplify (k₀ := 1) (c := 1) (by omega) (by omega) _ _ hk
  · simpa using hb
  · have h : d.choose (d-1) = d := by
      rw [Nat.choose_symm (show 1 ≤ d by omega), Nat.choose_one_right]
    rw [mul_one]
    exact h.ge.trans (Nat.choose_le_choose _ (by omega))

private lemma blocks_small {d k a : ℕ} (hd : 2 ≤ d) (he : Even d) (hl : d < 12)
    (hn : 12 ≤ d*k)
    (ha : a ≤ 2^d * d.factorial * (if d = 8 then 40 else 4)) :
    2 * a^k * k.factorial ≤ 2^(d*k) * (d*k).factorial := by
  have hb {t c : ℕ} (ht : a ≤ 2^d*d.factorial*c)
      (h1 : 2 * (2^d*d.factorial*c)^t * t.factorial ≤ 2^(d*t) * (d*t).factorial)
      (h2 : d*c ≤ (d*t+d).choose (d-1)) (hk : t ≤ k) :
      2 * a^k * k.factorial ≤ 2^(d*k) * (d*k).factorial :=
    amplify (by omega) ht
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht t))).trans h1) h2 hk
  obtain ⟨s, hs⟩ := he
  rcases (show d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 by omega) with h|h|h|h|h
  · subst h
    exact hb (t := 6) ha (by decide) (by decide) (by omega)
  · subst h
    exact hb (t := 3) ha (by decide) (by decide) (by omega)
  · subst h
    exact hb (t := 2) ha (by decide) (by decide) (by omega)
  · subst h
    exact hb (t := 2) ha (by decide) (by decide) (by omega)
  · subst h
    exact hb (t := 2) ha (by decide) (by decide) (by omega)

/-- Seek a system of k equal rational blocks with a primitive constituent B.
Only the kernel of the permutation action needs a faithful block representation.
The last condition records the cyclotomic degree constraint on abelian normals. -/
def H1 : Prop := ∀ n : ℕ, Even n → 12 ≤ n →
  ∀ H : Subgroup (GL (Fin n) ℚ), Finite H →
  (∀ x : H, GeneralLinearGroup.det x.val = 1) →
  (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ H < K) →
  (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
    ∃ (A : Subgroup (GL (Fin a) ℚ)) (B : Subgroup (GL (Fin b) ℚ)),
      Finite A ∧ Finite B ∧ ∃ f : H →* A × B, Function.Injective f ∧
        ∀ x : H, GeneralLinearGroup.det (f x).1.val * GeneralLinearGroup.det (f x).2.val = 1) →
  ∃ d k : ℕ, 2 ≤ d ∧ Even d ∧ 0 < k ∧ n = d*k ∧
    ∃ (B : Subgroup (GL (Fin d) ℚ)) (p : H →* Equiv.Perm (Fin k))
      (f : p.ker →* (Fin k → B)), Function.Injective f ∧ Finite B ∧
      (∀ x : B, GeneralLinearGroup.det x.val = 1) ∧
      (∀ K : Subgroup (GL (Fin d) ℚ), Finite K → ¬ B < K) ∧
      (∀ A : Subgroup B, A.Normal → IsMulCommutative A →
        IsCyclic A ∧ (Nat.card A).totient ≤ d)

/-- A Jordan index bound for the remaining large rational block groups.
The bound is a hypothesis even in the lower degrees of this range. -/
def H2 : Prop := ∀ d : ℕ, Even d → 12 ≤ d →
  ∀ B : Subgroup (GL (Fin d) ℚ), Finite B →
  (∀ x : B, GeneralLinearGroup.det x.val = 1) →
  (∀ K : Subgroup (GL (Fin d) ℚ), Finite K → ¬ B < K) →
  (∀ A : Subgroup B, A.Normal → IsMulCommutative A → IsCyclic A) →
  ∃ A : Subgroup B, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ (d+1).factorial

/-- Loose order bounds for the five possible small block sizes.
Degree eight has extra room for exceptional groups. -/
def H3 : Prop := ∀ d : ℕ, Even d → 2 ≤ d → d < 12 →
  ∀ B : Subgroup (GL (Fin d) ℚ), Finite B →
  (∀ x : B, GeneralLinearGroup.det x.val = 1) →
  (∀ K : Subgroup (GL (Fin d) ℚ), Finite K → ¬ B < K) →
  (∀ A : Subgroup B, A.Normal → IsMulCommutative A → IsCyclic A) →
  Nat.card B ≤ 2^d * d.factorial * (if d = 8 then 40 else 4)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a085495_R2_H2_R2.H2 := by
  intro hblock hindex hsmall n he hn H hf hdet hmax hns
  obtain ⟨d, k, hd, hev, hk, hdim, B, p, f, hinj, hb, hsign, hm, ha⟩ :=
    hblock n he hn H hf hdet hmax hns
  have hcyc : ∀ A : Subgroup B, A.Normal → IsMulCommutative A → IsCyclic A :=
    fun A h1 h2 => (ha A h1 h2).1
  have hker : Nat.card p.ker ≤ Nat.card B^k := by
    simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective f hinj
  have hind : p.ker.index ≤ k.factorial := by
    rw [Subgroup.index_ker]
    simpa only [Nat.card_perm, Nat.card_fin] using p.range.card_le_card_group
  have hc : Nat.card H ≤ Nat.card B^k * k.factorial := by
    rw [← p.ker.card_mul_index]
    exact Nat.mul_le_mul hker hind
  obtain ⟨K, hK, hsize⟩ := signed_order n
  refine ⟨K, hK, ?_⟩
  rw [hsize]
  refine (Nat.mul_le_mul_left 2 hc).trans ?_
  rw [hdim, ← mul_assoc]
  by_cases hl : 12 ≤ d
  · obtain ⟨A, hnormal, hab, hi⟩ := hindex d hev hl B hb hsign hm hcyc
    have hac : Nat.card A ≤ d^2 := totient_bound hl (ha A hnormal hab).2
    apply blocks_large hl hk
    rw [← A.card_mul_index]
    exact Nat.mul_le_mul hac hi
  · rw [hdim] at hn
    exact blocks_small hd hev (by omega) hn (hsmall d hev hd (by omega) B hb hsign hm hcyc)

end OMA.R_oeis_a085495_R2_H2_R2_H2_R1
