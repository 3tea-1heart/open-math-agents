import OMAReductions.R_Jacobson_jacobson_conjecture_R1_H2_R1

/-!
# Prime quotients and faithful cyclic modules

Choose a two-sided ideal maximal among those missing every full radical
power. The quotient is prime and every nonzero two-sided ideal in it
contains the image of a radical power. In the presence of zero divisors
we extract a singular radical element whose powers all have the same
left annihilator in the quotient.

Back in the original ring, sufficiently high powers of any nonnilpotent
radical element generate left and right ideals with zero two-sided core.
Thus both cyclic modules obtained by factoring out these one-sided
ideals are faithful, even though a power of that element kills their generators.
-/

namespace OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1_H1_R2

variable {S : Type} [Ring S]

private def colonLeft (P : Ideal S) (a : S) : Ideal S where
  carrier := {x | ∀ r : S, x * r * a ∈ P}
  zero_mem' := by intro r; simp
  add_mem' := by
    intro x y hx hy r
    simpa only [add_mul] using P.add_mem (hx r) (hy r)
  smul_mem' := by
    intro s x hx r
    change s * x * r * a ∈ P
    simpa only [mul_assoc] using P.mul_mem_left s (hx r)

private instance (P : Ideal S) (a : S) : (colonLeft P a).IsTwoSided where
  mul_mem_of_left := by
    intro x b hx r
    simpa only [mul_assoc] using hx (b * r)

private def colonRight (P I : Ideal S) [I.IsTwoSided] : Ideal S where
  carrier := {x | ∀ y ∈ I, y * x ∈ P}
  zero_mem' := by intro y _; simp
  add_mem' := by
    intro x z hx hz y hy
    rw [mul_add]
    exact P.add_mem (hx y hy) (hz y hy)
  smul_mem' := by
    intro s x hx y hy
    change y * (s * x) ∈ P
    rw [← mul_assoc]
    exact hx _ (I.mul_mem_right s hy)

private instance (P I : Ideal S) [P.IsTwoSided] [I.IsTwoSided] :
    (colonRight P I).IsTwoSided where
  mul_mem_of_left := by
    intro x b hx y hy
    rw [← mul_assoc]
    exact P.mul_mem_right b (hx y hy)

private theorem prime_cut [IsNoetherianRing S] (J : Ideal S) [J.IsTwoSided]
    (hn : ¬ IsNilpotent J) :
    ∃ P : Ideal S, P.IsTwoSided ∧ (∀ n : ℕ, ¬ J ^ n ≤ P) ∧
      (∀ I : Ideal S, I.IsTwoSided → P < I → ∃ n : ℕ, J ^ n ≤ I) ∧
      (∀ a b : S, a ∉ P → b ∉ P → ∃ r : S, a * r * b ∉ P) := by
  let A : Set (Ideal S) := {I | I.IsTwoSided ∧ ∀ n : ℕ, ¬ J ^ n ≤ I}
  have hA : A.Nonempty :=
    ⟨⊥, inferInstance, fun n h => hn ⟨n, le_antisymm h bot_le⟩⟩
  obtain ⟨P, ⟨ht, avoids⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian S S) A hA
  let _ : Ideal.IsTwoSided P := ht
  have cofinal (I : Ideal S) (hi : I.IsTwoSided) (lt : P < I) : ∃ n : ℕ, J ^ n ≤ I := by
    by_contra! h
    exact hmax I ⟨hi, h⟩ lt
  refine ⟨P, ht, avoids, cofinal, ?_⟩
  intro a b ha hb
  by_contra! h
  have hL : P < colonLeft P b := by
    refine lt_of_le_not_ge ?_ (fun le => ha (le (show a ∈ colonLeft P b from h)))
    intro x hx r
    exact Ideal.mul_mem_right _ P (Ideal.mul_mem_right _ P hx)
  obtain ⟨n, hn'⟩ := cofinal _ inferInstance hL
  have hR : P < colonRight P (J ^ n) := by
    have mem : b ∈ colonRight P (J ^ n) := by
      intro y hy
      simpa only [mul_one] using (show ∀ r : S, y * r * b ∈ P from hn' hy) 1
    refine lt_of_le_not_ge ?_ (fun le => hb (le mem))
    intro x hx y _
    exact Ideal.mul_mem_left P y hx
  obtain ⟨m, hm⟩ := cofinal _ inferInstance hR
  apply avoids (n + m)
  rw [Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_le.mpr fun x hx _ hy => (show ∀ z ∈ J ^ n, z * _ ∈ P from hm hy) x hx

private def ann (P : Ideal S) (a : S) : Ideal S where
  carrier := {x | x * a ∈ P}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x + y) * a ∈ P
    rw [add_mul]
    exact P.add_mem hx hy
  smul_mem' := by
    intro s x hx
    change s * x * a ∈ P
    rw [mul_assoc]
    exact P.mul_mem_left s hx

private theorem singular_powers [IsNoetherianRing S] (P J : Ideal S)
    [P.IsTwoSided] [J.IsTwoSided] (hj : ¬ J ≤ P)
    (hp : ∀ a b : S, a ∉ P → b ∉ P → ∃ r : S, a * r * b ∉ P)
    (a b : S) (ha : a ∉ P) (hab : b * a ∈ P) :
    ∃ x ∈ J, b * x ∈ P ∧ (∀ n : ℕ, x ^ n ∉ P) ∧
      ∀ y : S, ∀ n : ℕ, y * x ^ (n + 1) ∈ P ↔ y * x ∈ P := by
  let A : Set (Ideal S) := {I | ∃ z ∈ J, z ∉ P ∧ b * z ∈ P ∧ ann P z = I}
  have hA : A.Nonempty := by
    obtain ⟨u, hu, hnu⟩ : ∃ u ∈ J, u ∉ P := by
      by_contra! h
      exact hj (fun {_} => h _)
    obtain ⟨r, hr⟩ := hp a u ha hnu
    refine ⟨_, a * r * u, J.mul_mem_left _ hu, hr, ?_, rfl⟩
    simpa only [mul_assoc] using P.mul_mem_right u (P.mul_mem_right r hab)
  obtain ⟨I, ⟨z, hz, hnz, bz, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian S S) A hA
  obtain ⟨r, hr⟩ := hp z z hnz hnz
  let x := z * r
  have step (y : S) (hy : y * z ∈ P) : y * (x * z) ∈ P := by
    simpa only [x, mul_assoc] using P.mul_mem_right z (P.mul_mem_right r hy)
  have e : ann P (x * z) ≤ ann P z := by
    by_contra h
    exact hmax _ ⟨x * z, J.mul_mem_left _ hz, hr, step b bz, rfl⟩
      (lt_of_le_not_ge (fun {y} hy => step y hy) h)
  have cancel (y : S) (h : y * x * z ∈ P) : y * z ∈ P := by
    rw [mul_assoc] at h
    exact e h
  have iter (y : S) (n : ℕ) (h : y * x ^ n * z ∈ P) : y * z ∈ P := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ, ← mul_assoc] at h
      exact ih (cancel _ h)
  refine ⟨x, J.mul_mem_right r hz, ?_, ?_, ?_⟩
  · simpa only [x, mul_assoc] using P.mul_mem_right r bz
  · intro n h
    apply hnz
    have := iter 1 n (by rw [one_mul]; exact P.mul_mem_right z h)
    simpa using this
  · intro y n
    constructor
    · intro h
      have hy := iter y (n + 1) (P.mul_mem_right z h)
      simpa only [x, mul_assoc] using P.mul_mem_right r hy
    · intro h
      rw [pow_succ', ← mul_assoc]
      exact P.mul_mem_right _ h

private theorem faithful_powers [IsNoetherianRing S] [IsRightNoetherianRing S]
    (M J : Ideal S) (hm : M ≠ ⊥)
    (least : ∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I)
    (hl : J * M = ⊥) (hr : M * J = ⊥) (x : S) (hx : x ∈ J) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ I : Ideal S, I.IsTwoSided → I ≠ ⊥ →
      ∃ a ∈ I, (∀ s : S, a ≠ s * x ^ k) ∧ (∀ s : S, a ≠ x ^ k * s) := by
  obtain ⟨l, hL⟩ := Filter.eventually_atTop.mp
    (Module.End.eventually_disjoint_ker_pow_range_pow (LinearMap.mulRight S x))
  obtain ⟨r, hR⟩ := Filter.eventually_atTop.mp
    (Module.End.eventually_disjoint_ker_pow_range_pow (LinearMap.mulLeft Sᵐᵒᵖ x))
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ M, a ≠ (0 : S) := by
    by_contra! h
    exact hm (le_antisymm (fun {a} ha => Ideal.mem_bot.mpr (h a ha)) bot_le)
  refine ⟨l + r + 1, ?_⟩
  intro k hk I ht hi
  have hpow : x ^ k ∈ J := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [pow_succ]
    exact J.mul_mem_left _ hx
  have dl : Disjoint (LinearMap.ker (LinearMap.mulRight S (x ^ k)))
      (LinearMap.range (LinearMap.mulRight S (x ^ k))) := by
    simpa using hL k (by omega)
  have dr : Disjoint (LinearMap.ker (LinearMap.mulLeft Sᵐᵒᵖ (x ^ k)))
      (LinearMap.range (LinearMap.mulLeft Sᵐᵒᵖ (x ^ k))) := by
    simpa using hR k (by omega)
  refine ⟨a, least I hi ha, ?_, ?_⟩
  · intro s hs
    have hz : a * x ^ k = 0 := Ideal.mem_bot.mp (hr ▸ Ideal.mul_mem_mul ha hpow)
    exact hne (Submodule.disjoint_def.mp dl a (LinearMap.mem_ker.mpr hz) ⟨s, hs.symm⟩)
  · intro s hs
    have hz : x ^ k * a = 0 := Ideal.mem_bot.mp (hl ▸ Ideal.mul_mem_mul hpow ha)
    exact hne (Submodule.disjoint_def.mp dr a (LinearMap.mem_ker.mpr hz) ⟨s, hs.symm⟩)

private theorem scalar_mem (P : Ideal S) [P.IsTwoSided]
    (hp : ∀ a b : S, a ∉ P → b ∉ P → ∃ r : S, a * r * b ∉ P)
    (p e : ℕ) (hc : ringChar S = p ^ e) : (p : S) ∈ P := by
  have zero : (p : S) ^ e ∈ P := by
    rw [← Nat.cast_pow, ← hc, ringChar.Nat.cast_ringChar]
    exact P.zero_mem
  by_contra h
  apply (show ∀ n : ℕ, (p : S) ^ n ∉ P from ?_) e zero
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    intro hone
    exact h (by simpa using P.mul_mem_left (p : S) hone)
  | succ n ih =>
    obtain ⟨r, hr⟩ := hp _ _ ih h
    intro he
    apply hr
    rw [mul_assoc, ← (Nat.cast_commute p r).eq, ← mul_assoc, ← pow_succ]
    exact P.mul_mem_right _ he

/-- The quotient is a domain. Every lift in the radical of a nonzero
element of its image gives faithful cyclic modules on both sides. -/
def H1 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M : Ideal S) [M.IsTwoSided], M ≠ ⊥ →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) →
    M ^ 2 = 0 → Ring.jacobson S * M = 0 → M * Ring.jacobson S = 0 →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) →
    (¬ ∃ f : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (f q) = q) →
    ∀ p e : ℕ, p.Prime → 0 < e → ringChar S = p ^ e →
    (∀ x ∈ M, (p : S) * x = 0) →
    ∀ (P : Ideal S) [P.IsTwoSided], M ≤ P → (p : S) ∈ P →
    (∀ n : ℕ, ¬ Ring.jacobson S ^ n ≤ P) →
    (∀ I : Ideal S, I.IsTwoSided → P < I → ∃ n : ℕ, Ring.jacobson S ^ n ≤ I) →
    (∀ a b : S, a ∉ P → b ∉ P → a * b ∉ P) →
    (∀ x ∈ Ring.jacobson S, x ∉ P →
      ∃ N : ℕ, ∀ k ≥ N, ∀ I : Ideal S, I.IsTwoSided → I ≠ ⊥ →
        ∃ a ∈ I, (∀ s : S, a ≠ s * x ^ k) ∧ (∀ s : S, a ≠ x ^ k * s)) →
    False

/-- The prime quotient has zero divisors. One radical element with
faithful cyclic modules has a stable, nonzero left annihilator modulo P. -/
def H2 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M : Ideal S) [M.IsTwoSided], M ≠ ⊥ →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) →
    M ^ 2 = 0 → Ring.jacobson S * M = 0 → M * Ring.jacobson S = 0 →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) →
    (¬ ∃ f : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (f q) = q) →
    ∀ p e : ℕ, p.Prime → 0 < e → ringChar S = p ^ e →
    (∀ x ∈ M, (p : S) * x = 0) →
    ∀ (P : Ideal S) [P.IsTwoSided], M ≤ P → (p : S) ∈ P →
    (∀ n : ℕ, ¬ Ring.jacobson S ^ n ≤ P) →
    (∀ I : Ideal S, I.IsTwoSided → P < I → ∃ n : ℕ, Ring.jacobson S ^ n ≤ I) →
    (∀ a b : S, a ∉ P → b ∉ P → ∃ r : S, a * r * b ∉ P) →
    ∀ x ∈ Ring.jacobson S, (∀ n : ℕ, x ^ n ∉ P) →
    (∃ b : S, b ∉ P ∧ b * x ∈ P) →
    (∀ y : S, ∀ n : ℕ, y * x ^ (n + 1) ∈ P ↔ y * x ∈ P) →
    (∃ N : ℕ, ∀ k ≥ N, ∀ I : Ideal S, I.IsTwoSided → I ≠ ⊥ →
        ∃ a ∈ I, (∀ s : S, a ≠ s * x ^ k) ∧ (∀ s : S, a ≠ x ^ k * s)) →
    False

theorem main : H1 → H2 → OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1.H1 := by
  intro domain singular S _ _ _ M _ hm least sq hl hr quot nonsplit p e prime pos hc kill
  by_contra hn
  obtain ⟨P, ht, avoids, cofinal, hp⟩ := prime_cut (Ring.jacobson S) hn
  let _ : P.IsTwoSided := ht
  have hj : ¬ Ring.jacobson S ≤ P := by simpa only [Submodule.pow_one] using avoids 1
  have mp : M ≤ P := by
    intro a ha
    by_contra h
    apply hj
    intro b hb
    by_contra h'
    obtain ⟨r, hne⟩ := hp a b h h'
    apply hne
    have hmem := Ideal.mul_mem_mul (M.mul_mem_right r ha) hb
    rw [hr] at hmem
    rw [show a * r * b = 0 from hmem]
    exact P.zero_mem
  have scalar := scalar_mem P hp p e hc
  have faithful := faithful_powers M (Ring.jacobson S) hm least hl hr
  by_cases hd : ∀ a b : S, a ∉ P → b ∉ P → a * b ∉ P
  · exact domain S M hm least sq hl hr quot nonsplit p e prime pos hc kill
      P mp scalar avoids cofinal hd (fun x hx _ => faithful x hx)
  push Not at hd
  obtain ⟨b, a, hb, ha, hab⟩ := hd
  obtain ⟨x, hx, bx, powers, stable⟩ :=
    singular_powers P (Ring.jacobson S) hj hp a b ha hab
  exact singular S M hm least sq hl hr quot nonsplit p e prime pos hc kill
    P mp scalar avoids cofinal hp x hx powers ⟨b, hb, bx⟩ stable (faithful x hx)

end OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1_H1_R2
