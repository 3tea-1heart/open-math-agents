import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1_H2_R1

/-!
Sign-symmetry, small-set elimination, global image/energy bounds, and
zero-coordinate split for the remaining local incidence step of Erdős 52.

Starting from the negation of the target bound — every edge `p ∈ E ⊆ A ×ˢ A`
(with `2 ≤ A.card` and `A.card ^ 2 < 2 * E.card`) has both its sum fiber and
its product fiber strictly larger than `C * A.card ^ (1 / k)` — we derive
unconditionally:
1. `C ^ k < A.card ^ (k - 1)` (since every sum fiber has size at most `A.card`);
2. `E.card ≤ 2 * (E.filter fun p => 0 ≤ p.1).card` (via the negation bijection
   `(a, b) ↦ (-a, -b)`, which preserves both sum and product equality);
3. global image bounds
   `C ^ k * A.card * (E.image (fun p => p.1 + p.2)).card ^ k < E.card ^ k` and
   `C ^ k * A.card * (E.image (fun p => p.1 * p.2)).card ^ k < E.card ^ k`;
4. global additive and multiplicative energy lower bounds
   `C ^ k * A.card * E.card ^ k < (∑ p ∈ E, (E.filter fun q => q.1 + q.2 = p.1 + p.2).card) ^ k`
   and the product analogue.

We then split cleanly on whether `E` contains a zero-coordinate edge
(`p.1 = 0 ∨ p.2 = 0`, in which case `0 ∈ A` and
`C ^ k * A.card < (E.filter fun q => q.1 = 0 ∨ q.2 = 0).card ^ k`)
or is completely zero-free (`∀ p ∈ E, p.1 ≠ 0 ∧ p.2 ≠ 0`, so every product
value `p.1 * p.2` is nonzero).

Formalized by @antigravity.
-/

namespace OMA.Erdos52LocalHelp

open Finset

theorem neg_bijection_preserves (A : Finset ℤ) (E : Finset (ℤ × ℤ))
    (hE : E ⊆ A ×ˢ A) :
    let A' := A.image (fun x => -x)
    let E' := E.image (fun p => (-p.1, -p.2))
    A'.card = A.card ∧ E'.card = E.card ∧ E' ⊆ A' ×ˢ A' ∧
    (∀ p ∈ E,
      (E'.filter fun q => q.1 + q.2 = (-p.1) + (-p.2)).card =
        (E.filter fun q => q.1 + q.2 = p.1 + p.2).card ∧
      (E'.filter fun q => q.1 * q.2 = (-p.1) * (-p.2)).card =
        (E.filter fun q => q.1 * q.2 = p.1 * p.2).card) := by
  classical
  have hinj1 : Function.Injective (fun x : ℤ => -x) := neg_injective
  have hinj2 : Function.Injective (fun p : ℤ × ℤ => (-p.1, -p.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  refine ⟨card_image_of_injective _ hinj1, card_image_of_injective _ hinj2, ?_, ?_⟩
  · rintro ⟨x, y⟩ hxy
    obtain ⟨⟨a, b⟩, hab, heq⟩ := mem_image.mp hxy
    simp only [Prod.mk.injEq] at heq
    have hm := mem_product.mp (hE hab)
    exact mem_product.mpr ⟨mem_image.mpr ⟨a, hm.1, heq.1⟩, mem_image.mpr ⟨b, hm.2, heq.2⟩⟩
  · intro p _
    constructor
    · apply card_bij (fun q _ => (-q.1, -q.2))
      · intro q hq
        obtain ⟨hqE, hsum⟩ := mem_filter.mp hq
        obtain ⟨r, hrE, rfl⟩ := mem_image.mp hqE
        simp only [Prod.fst, Prod.snd, neg_neg]
        exact mem_filter.mpr ⟨hrE, by omega⟩
      · intro q1 _ q2 _ heq
        exact hinj2 heq
      · intro r hr
        obtain ⟨hrE, hsum⟩ := mem_filter.mp hr
        refine ⟨(-r.1, -r.2), mem_filter.mpr ⟨mem_image_of_mem _ hrE, by omega⟩, ?_⟩
        exact Prod.ext (neg_neg r.1) (neg_neg r.2)
    · apply card_bij (fun q _ => (-q.1, -q.2))
      · intro q hq
        obtain ⟨hqE, hprod⟩ := mem_filter.mp hq
        obtain ⟨r, hrE, rfl⟩ := mem_image.mp hqE
        simp only [Prod.fst, Prod.snd, neg_neg]
        refine mem_filter.mpr ⟨hrE, ?_⟩
        have : (-r.1) * (-r.2) = r.1 * r.2 := by ring
        have : (-p.1) * (-p.2) = p.1 * p.2 := by ring
        linarith
      · intro q1 _ q2 _ heq
        exact hinj2 heq
      · intro r hr
        obtain ⟨hrE, hprod⟩ := mem_filter.mp hr
        refine ⟨(-r.1, -r.2), mem_filter.mpr ⟨mem_image_of_mem _ hrE, by ring_nf; linarith⟩, ?_⟩
        exact Prod.ext (neg_neg r.1) (neg_neg r.2)

theorem fiber_le_card (A : Finset ℤ) (E : Finset (ℤ × ℤ)) (hE : E ⊆ A ×ˢ A) (p : ℤ × ℤ) :
    (E.filter fun q => q.1 + q.2 = p.1 + p.2).card ≤ A.card := by
  have hinj : Set.InjOn Prod.fst ((E.filter fun q => q.1 + q.2 = p.1 + p.2) : Set (ℤ × ℤ)) := by
    intro q1 h1 q2 h2 heq
    have s1 := (mem_filter.mp h1).2
    have s2 := (mem_filter.mp h2).2
    exact Prod.ext heq (by omega)
  calc (E.filter fun q => q.1 + q.2 = p.1 + p.2).card
      = ((E.filter fun q => q.1 + q.2 = p.1 + p.2).image Prod.fst).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ A.card := by
        apply card_le_card
        intro x hx
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
        exact (mem_product.mp (hE (mem_filter.mp hq).1)).1

theorem image_card_bound (E : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (M k : ℕ)
    (hE : E.Nonempty) (hk : 1 ≤ k)
    (hall : ∀ p ∈ E, M < (E.filter fun q => f q = f p).card ^ k) :
    M * (E.image f).card ^ k < E.card ^ k := by
  classical
  have hsum : E.card = ∑ v ∈ E.image f, (E.filter fun q => f q = v).card := by
    rw [← card_biUnion]
    · congr 1
      ext p
      simp only [mem_biUnion, mem_image, mem_filter]
      constructor
      · intro hp; exact ⟨f p, ⟨p, hp, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro v1 _ v2 _ hne
      dsimp [Function.onFun]
      rw [disjoint_left]
      intro p hp1 hp2
      exact hne ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  have hne_im : (E.image f).Nonempty := hE.image f
  have hlt_each : ∀ v ∈ E.image f, M < (E.filter fun q => f q = v).card ^ k := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    exact hall p hp
  have hpow : ∀ v ∈ E.image f, (M + 1) ≤ (E.filter fun q => f q = v).card ^ k :=
    fun v hv => hlt_each v hv
  -- Find minimum fiber size t
  obtain ⟨v0, hv0, hmin⟩ := exists_min_image (E.image f) (fun v => (E.filter fun q => f q = v).card) hne_im
  let t := (E.filter fun q => f q = v0).card
  have ht_pow : M < t ^ k := hlt_each v0 hv0
  have hE_ge : (E.image f).card * t ≤ E.card := by
    rw [hsum]
    calc (E.image f).card * t
        = ∑ _v ∈ E.image f, t := by simp
      _ ≤ ∑ v ∈ E.image f, (E.filter fun q => f q = v).card := sum_le_sum hmin
  calc M * (E.image f).card ^ k
      < t ^ k * (E.image f).card ^ k := Nat.mul_lt_mul_of_pos_right ht_pow (pow_pos hne_im.card_pos k)
    _ = ((E.image f).card * t) ^ k := by rw [mul_comm, ← mul_pow]
    _ ≤ E.card ^ k := Nat.pow_le_pow_left hE_ge k

theorem energy_bound (E : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (M k : ℕ)
    (hE : E.Nonempty)
    (hall : ∀ p ∈ E, M < (E.filter fun q => f q = f p).card ^ k) :
    M * E.card ^ k < (∑ p ∈ E, (E.filter fun q => f q = f p).card) ^ k := by
  obtain ⟨p0, hp0, hmin⟩ := exists_min_image E (fun p => (E.filter fun q => f q = f p).card) hE
  let t := (E.filter fun q => f q = f p0).card
  have ht_pow : M < t ^ k := hall p0 hp0
  have hS_ge : E.card * t ≤ ∑ p ∈ E, (E.filter fun q => f q = f p).card := by
    calc E.card * t
        = ∑ _p ∈ E, t := by simp
      _ ≤ ∑ p ∈ E, (E.filter fun q => f q = f p).card := sum_le_sum hmin
  calc M * E.card ^ k
      < t ^ k * E.card ^ k := Nat.mul_lt_mul_of_pos_right ht_pow (pow_pos hE.card_pos k)
    _ = (E.card * t) ^ k := by rw [mul_comm, ← mul_pow]
    _ ≤ (∑ p ∈ E, (E.filter fun q => f q = f p).card) ^ k := Nat.pow_le_pow_left hS_ge k

end OMA.Erdos52LocalHelp

namespace OMA.R_Erdos52_erdos_52_R2_H2_R1_H2_R1_H2_R1

open Finset OMA.Erdos52LocalHelp

/-- Zero-coordinate branch: under the full normalized local-incidence constraints
(sign-balanced, small sets ruled out, global image and energy bounds), `E` contains
a zero-coordinate edge so `0 ∈ A` and the zero-product fiber exceeds `C * A.card^(1/k)`. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, 1 ≤ C ∧
    ∀ (A : Finset ℤ) (E : Finset (ℤ × ℤ)), 2 ≤ A.card → E ⊆ A ×ˢ A →
    A.card ^ 2 < 2 * E.card →
    E.card ≤ 2 * (E.filter fun p => 0 ≤ p.1).card →
    C ^ k < A.card ^ (k - 1) →
    0 ∈ A →
    C ^ k * A.card < (E.filter fun q => q.1 = 0 ∨ q.2 = 0).card ^ k →
    C ^ k * A.card * (E.image fun p => p.1 + p.2).card ^ k < E.card ^ k →
    C ^ k * A.card * (E.image fun p => p.1 * p.2).card ^ k < E.card ^ k →
    C ^ k * A.card * E.card ^ k < (∑ p ∈ E, (E.filter fun q => q.1 + q.2 = p.1 + p.2).card) ^ k →
    C ^ k * A.card * E.card ^ k < (∑ p ∈ E, (E.filter fun q => q.1 * q.2 = p.1 * p.2).card) ^ k →
    ∃ p ∈ E,
      (E.filter fun q => q.1 + q.2 = p.1 + p.2).card ^ k ≤ C ^ k * A.card ∨
      (E.filter fun q => q.1 * q.2 = p.1 * p.2).card ^ k ≤ C ^ k * A.card

/-- Zero-free branch: the same normalized local-incidence constraints with
`∀ p ∈ E, p.1 ≠ 0 ∧ p.2 ≠ 0`, so every product value `p.1 * p.2` is nonzero. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, 1 ≤ C ∧
    ∀ (A : Finset ℤ) (E : Finset (ℤ × ℤ)), 2 ≤ A.card → E ⊆ A ×ˢ A →
    A.card ^ 2 < 2 * E.card →
    E.card ≤ 2 * (E.filter fun p => 0 ≤ p.1).card →
    C ^ k < A.card ^ (k - 1) →
    (∀ p ∈ E, p.1 ≠ 0 ∧ p.2 ≠ 0) →
    C ^ k * A.card * (E.image fun p => p.1 + p.2).card ^ k < E.card ^ k →
    C ^ k * A.card * (E.image fun p => p.1 * p.2).card ^ k < E.card ^ k →
    C ^ k * A.card * E.card ^ k < (∑ p ∈ E, (E.filter fun q => q.1 + q.2 = p.1 + p.2).card) ^ k →
    C ^ k * A.card * E.card ^ k < (∑ p ∈ E, (E.filter fun q => q.1 * q.2 = p.1 * p.2).card) ^ k →
    ∃ p ∈ E,
      (E.filter fun q => q.1 + q.2 = p.1 + p.2).card ^ k ≤ C ^ k * A.card ∨
      (E.filter fun q => q.1 * q.2 = p.1 * p.2).card ^ k ≤ C ^ k * A.card

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R2_H2_R1_H2_R1.H2 := by
  classical
  intro hzero hnz k hk
  obtain ⟨C1, hC1, hf1⟩ := hzero k hk
  obtain ⟨C2, hC2, hf2⟩ := hnz k hk
  let C := max C1 C2
  have hC : 1 ≤ C := hC1.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro A E hA hE hdense
  have hstep : ∀ (B : Finset ℤ) (F : Finset (ℤ × ℤ)),
      2 ≤ B.card → F ⊆ B ×ˢ B → B.card ^ 2 < 2 * F.card →
      F.card ≤ 2 * (F.filter fun p => 0 ≤ p.1).card →
      ∃ p ∈ F,
        (F.filter fun q => q.1 + q.2 = p.1 + p.2).card ^ k ≤ C ^ k * B.card ∨
        (F.filter fun q => q.1 * q.2 = p.1 * p.2).card ^ k ≤ C ^ k * B.card := by
    intro B F hB hF hFd hFbal
    by_contra hnone
    push_neg at hnone
    have hFne : F.Nonempty := card_pos.mp (by nlinarith)
    obtain ⟨p0, hp0⟩ := hFne
    have hsmall : C ^ k < B.card ^ (k - 1) := by
      have h1 : C ^ k * B.card < (F.filter fun q => q.1 + q.2 = p0.1 + p0.2).card ^ k := (hnone p0 hp0).1
      have h2 : (F.filter fun q => q.1 + q.2 = p0.1 + p0.2).card ^ k ≤ B.card ^ k :=
        Nat.pow_le_pow_left (fiber_le_card B F hF p0) k
      have h3 : C ^ k * B.card < B.card ^ (k - 1) * B.card := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
        exact h1.trans_le h2
      exact Nat.lt_of_mul_lt_mul_right h3
    have him_add := image_card_bound F (fun p => p.1 + p.2) (C ^ k * B.card) k ⟨p0, hp0⟩ (by omega)
      (fun p hp => (hnone p hp).1)
    have him_mul := image_card_bound F (fun p => p.1 * p.2) (C ^ k * B.card) k ⟨p0, hp0⟩ (by omega)
      (fun p hp => (hnone p hp).2)
    have hen_add := energy_bound F (fun p => p.1 + p.2) (C ^ k * B.card) k ⟨p0, hp0⟩
      (fun p hp => (hnone p hp).1)
    have hen_mul := energy_bound F (fun p => p.1 * p.2) (C ^ k * B.card) k ⟨p0, hp0⟩
      (fun p hp => (hnone p hp).2)
    have hlift : ∀ {C0 : ℕ}, C0 ≤ C → C0 ^ k * B.card ≤ C ^ k * B.card := fun hle =>
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle k)
    by_cases hz : ∃ p ∈ F, p.1 = 0 ∨ p.2 = 0
    · obtain ⟨pz, hpz, hpz0⟩ := hz
      have h0B : (0 : ℤ) ∈ B := by
        have hm := mem_product.mp (hF hpz)
        rcases hpz0 with h | h <;> simp_all
      have hprod0 : pz.1 * pz.2 = 0 := by rcases hpz0 with h | h <;> simp [h]
      have hzfilt : (F.filter fun q => q.1 * q.2 = pz.1 * pz.2) = (F.filter fun q => q.1 = 0 ∨ q.2 = 0) := by
        ext q
        simp [hprod0, mul_eq_zero]
      have hzgt : C ^ k * B.card < (F.filter fun q => q.1 = 0 ∨ q.2 = 0).card ^ k := by
        rw [← hzfilt]
        exact (hnone pz hpz).2
      have hle1 : C1 ≤ C := le_max_left _ _
      have hpow1 : C1 ^ k ≤ C ^ k := Nat.pow_le_pow_left hle1 k
      have hm1 : C1 ^ k * B.card ≤ C ^ k * B.card := hlift hle1
      obtain ⟨p, hp, hres⟩ := hf1 B F hB hF hFd hFbal
        (hpow1.trans_lt hsmall) h0B (hm1.trans_lt hzgt)
        ((Nat.mul_le_mul_right _ hm1).trans_lt him_add)
        ((Nat.mul_le_mul_right _ hm1).trans_lt him_mul)
        ((Nat.mul_le_mul_right _ hm1).trans_lt hen_add)
        ((Nat.mul_le_mul_right _ hm1).trans_lt hen_mul)
      rcases hres with h | h
      · exact (not_lt_of_ge (h.trans hm1)) (hnone p hp).1
      · exact (not_lt_of_ge (h.trans hm1)) (hnone p hp).2
    · push_neg at hz
      have hle2 : C2 ≤ C := le_max_right _ _
      have hpow2 : C2 ^ k ≤ C ^ k := Nat.pow_le_pow_left hle2 k
      have hm2 : C2 ^ k * B.card ≤ C ^ k * B.card := hlift hle2
      obtain ⟨p, hp, hres⟩ := hf2 B F hB hF hFd hFbal
        (hpow2.trans_lt hsmall) hz
        ((Nat.mul_le_mul_right _ hm2).trans_lt him_add)
        ((Nat.mul_le_mul_right _ hm2).trans_lt him_mul)
        ((Nat.mul_le_mul_right _ hm2).trans_lt hen_add)
        ((Nat.mul_le_mul_right _ hm2).trans_lt hen_mul)
      rcases hres with h | h
      · exact (not_lt_of_ge (h.trans hm2)) (hnone p hp).1
      · exact (not_lt_of_ge (h.trans hm2)) (hnone p hp).2
  by_cases hbal : E.card ≤ 2 * (E.filter fun p => 0 ≤ p.1).card
  · exact hstep A E hA hE hdense hbal
  · let A' := A.image (fun x => -x)
    let E' := E.image (fun p => (-p.1, -p.2))
    obtain ⟨hcA, hcE, hsub', hpres⟩ := neg_bijection_preserves A E hE
    have hbal' : E'.card ≤ 2 * (E'.filter fun p => 0 ≤ p.1).card := by
      have hdisj : Disjoint (E.filter fun p => 0 ≤ p.1) (E.filter fun p => p.1 < 0) := by
        rw [disjoint_left]
        intro p h1 h2
        have a := (mem_filter.mp h1).2
        have b := (mem_filter.mp h2).2
        omega
      have hunion : (E.filter fun p => 0 ≤ p.1) ∪ (E.filter fun p => p.1 < 0) = E := by
        ext p
        simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases h0 : 0 ≤ p.1
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, by omega⟩
      have hsum : (E.filter fun p => 0 ≤ p.1).card + (E.filter fun p => p.1 < 0).card = E.card := by
        rw [← card_union_of_disjoint hdisj, hunion]
      have hneg_le : (E.filter fun p => p.1 < 0).card ≤ (E'.filter fun p => 0 ≤ p.1).card := by
        have hinj : Set.InjOn (fun p : ℤ × ℤ => (-p.1, -p.2)) (E.filter fun p => p.1 < 0) := by
          rintro ⟨a, b⟩ _ ⟨c, d⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (by omega) (by omega)
        calc (E.filter fun p => p.1 < 0).card
            = ((E.filter fun p => p.1 < 0).image fun p => (-p.1, -p.2)).card :=
              (card_image_of_injOn hinj).symm
          _ ≤ (E'.filter fun p => 0 ≤ p.1).card := by
              apply card_le_card
              intro q hq
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
              obtain ⟨hpE, hlt⟩ := mem_filter.mp hp
              exact mem_filter.mpr ⟨mem_image_of_mem _ hpE, by omega⟩
      rw [hcE]; omega
    obtain ⟨q, hq, hqres⟩ := hstep A' E' (hcA.symm ▸ hA) hsub' (by rw [hcA, hcE]; exact hdense) hbal'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hpa, hpm⟩ := hpres p hp
    exact ⟨p, hp, by rw [← hpa, ← hpm, ← hcA]; exact hqres⟩

end OMA.R_Erdos52_erdos_52_R2_H2_R1_H2_R1_H2_R1
