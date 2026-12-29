import OMAStatements.S_mo_338256_c2

namespace OMA.P_mo_338256_c2
open OMA.S_mo_338256_c2

/-- A Sylow subgroup whose index is q, with no divisor of q other than 1 congruent to 1 mod p, is
normal of order p. -/
theorem exists_normal {G : Type} [Group G] (p q : ℕ) [hp : Fact p.Prime] (hq : q.Prime)
    (hG : Nat.card G = p * q) (hpq : p ≠ q) (hmod : ¬ q ≡ 1 [MOD p]) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hG]; exact Nat.mul_ne_zero hp.out.ne_zero hq.ne_zero)
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hcard : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul hp.out.ne_zero hq.ne_zero]
    simp [hp.out.factorization, hq.factorization, hpq, Ne.symm hpq]
  have hidx : (P : Subgroup G).index = q := by
    have h := (P : Subgroup G).card_mul_index
    rw [hG] at h
    have h2 : Nat.card (P : Subgroup G) = p := hcard
    rw [h2] at h
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos h
  have hdvd : Nat.card (Sylow p G) ∣ q := hidx ▸ P.card_dvd_index
  have hone : Nat.card (Sylow p G) = 1 := by
    rcases (Nat.dvd_prime hq).1 hdvd with h | h
    · exact h
    · exact absurd (h ▸ card_sylow_modEq_one p G) hmod
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 hone).1
  exact ⟨P, P.normal_of_subsingleton, hcard⟩

/-- If a word is a law in the quotient by P, then its values in G lie in P. -/
theorem lift_mem {G : Type} [Group G] (P : Subgroup G) [P.Normal] {W : Set (FreeGroup ℕ)}
    (h : InVariety W (G ⧸ P)) {w : FreeGroup ℕ} (hw : w ∈ W) (f : ℕ → G) :
    FreeGroup.lift f w ∈ P := by
  rw [← QuotientGroup.eq_one_iff]
  have h1 := h w hw (fun i => (f i : G ⧸ P))
  have h2 : (QuotientGroup.mk' P).comp (FreeGroup.lift f)
      = FreeGroup.lift (fun i => (f i : G ⧸ P)) := by
    ext i; simp
  rw [← h2] at h1
  exact h1

theorem card_quot {G : Type} [Group G] (P : Subgroup G) (p q : ℕ) (hp : 0 < p)
    (hG : Nat.card G = p * q) (hP : Nat.card P = p) : Nat.card (G ⧸ P) = q := by
  have h := P.card_mul_index
  rw [hG, hP] at h
  exact Nat.eq_of_mul_eq_mul_left hp h

/-- An order set that contains 3 and 5 contains 15. -/
theorem fifteen_mem (W : Set (FreeGroup ℕ)) (h3 : 3 ∈ orderSet W) (h5 : 5 ∈ orderSet W) :
    15 ∈ orderSet W := by
  refine ⟨by norm_num, fun G _ hG w hw f => ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨P, hPn, hP⟩ := exists_normal (G := G) 3 5 (by norm_num) (by rw [hG]) (by norm_num)
    (by decide)
  obtain ⟨Q, hQn, hQ⟩ := exists_normal (G := G) 5 3 (by norm_num) (by rw [hG]) (by norm_num)
    (by decide)
  have h1 := lift_mem P (h5.2 (G ⧸ P) (card_quot P 3 5 (by norm_num) (by rw [hG]) hP)) hw f
  have h2 := lift_mem Q (h3.2 (G ⧸ Q) (card_quot Q 5 3 (by norm_num) (by rw [hG]) hQ)) hw f
  have h4 : P ⊓ Q = ⊥ := Subgroup.inf_eq_bot_of_coprime (by rw [hP, hQ]; norm_num)
  have h6 : FreeGroup.lift f w ∈ P ⊓ Q := ⟨h1, h2⟩
  rw [h4] at h6
  exact Subgroup.mem_bot.1 h6

end OMA.P_mo_338256_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338256_c2.main) := by
  intro h
  obtain ⟨W, hW⟩ := h {1, 3, 5} ⟨1, by simp⟩
    (by
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      omega)
    (by
      intro a ha b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · exact Or.inl (Nat.dvd_one.1 hb)
      · rcases (Nat.dvd_prime (by norm_num)).1 hb with h | h <;> simp [h]
      · rcases (Nat.dvd_prime (by norm_num)).1 hb with h | h <;> simp [h])
    (by
      rintro ⟨n, hn, hk⟩
      have h3 := hk 3
      have h8 : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
      omega)
  have h3 : 3 ∈ OMA.S_mo_338256_c2.orderSet W := by rw [← hW]; simp
  have h5 : 5 ∈ OMA.S_mo_338256_c2.orderSet W := by rw [← hW]; simp
  have h15 := OMA.P_mo_338256_c2.fifteen_mem W h3 h5
  rw [← hW] at h15
  simp at h15
