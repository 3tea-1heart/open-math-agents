import OMAStatements.S_mo_77413

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace OMA.S_mo_77413

private abbrev Fiber (N p : ℕ) :=
  (Gamma0 N) ⧸ (Gamma0 (N * p)).subgroupOf (Gamma0 N)

private abbrev coset (p : ℕ) {N : ℕ} (g : Gamma0 N) : Fiber N p :=
  QuotientGroup.mk g

private lemma lower_dvd {N : ℕ} (g : Gamma0 N) : (N : ℤ) ∣ g.val 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property)

-- 第一列写成 (a, N x)。在相对陪集上比较两列时，先在整数中约去 N。
private lemma coset_eq_iff {N p : ℕ} (hN : N ≠ 0) (g h : Gamma0 N) {x y : ℤ}
    (hg : g.val 1 0 = (N : ℤ) * x) (hh : h.val 1 0 = (N : ℤ) * y) :
    coset p g = coset p h ↔
      (g.val 0 0 : ZMod p) * y = (x : ZMod p) * h.val 0 0 := by
  rw [coset, coset, QuotientGroup.eq, Subgroup.mem_subgroupOf, Gamma0_mem,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
  change (N : ℤ) * p ∣ (g.val⁻¹ * h.val) 1 0 ↔ _
  rw [coe_mul, (Matrix.two_mul_expl _ _).2.2.1, SL2_inv_expl]
  change (N : ℤ) * p ∣ -(g.val 1 0) * h.val 0 0 + g.val 0 0 * h.val 1 0 ↔ _
  rw [hg, hh, show -((N : ℤ) * x) * h.val 0 0 + g.val 0 0 * (N * y) =
      (N : ℤ) * (g.val 0 0 * y - x * h.val 0 0) by ring,
    mul_dvd_mul_iff_left (by exact_mod_cast hN : (N : ℤ) ≠ 0),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    sub_eq_zero]

private def affine (N : ℕ) (x : ℤ) : Gamma0 N :=
  ⟨⟨!![1, 0; (N : ℤ) * x, 1], by simp [det_fin_two_of]⟩,
    Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨x, rfl⟩)⟩

private def exceptional (N : ℕ) (t : ℤ) : Gamma0 N :=
  ⟨⟨!![1 + (N : ℤ) * t, t; N, 1], by rw [det_fin_two_of]; ring⟩,
    Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_refl _))⟩

-- 每个有限斜率有一个代表。只有 p 不整除 N 时才有无穷远点。
private lemma fiber_card {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) :
    Nat.card (Fiber N p) = if p ∣ N then p else p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let f (x : ZMod p) := coset p (affine N x.val)
  have hf (x : ZMod p) (g : Gamma0 N) {y : ℤ} (hy : g.val 1 0 = (N : ℤ) * y) :
      f x = coset p g ↔ (y : ZMod p) = x * g.val 0 0 := by
    change coset p (affine N x.val) = coset p g ↔ _
    rw [coset_eq_iff hN _ _ (x := (x.val : ℤ)) rfl hy]
    change ((1 : ℤ) : ZMod p) * y = ((x.val : ℤ) : ZMod p) * g.val 0 0 ↔ _
    rw [Int.cast_one, one_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hinj : Function.Injective f := by
    intro x z he
    have he' := (hf x (affine N z.val) (y := (z.val : ℤ)) rfl).mp he
    change ((z.val : ℤ) : ZMod p) = x * ((1 : ℤ) : ZMod p) at he'
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one, mul_one] at he'
    exact he'.symm
  have cover (g : Gamma0 N) (ha : (g.val 0 0 : ZMod p) ≠ 0) :
      ∃ x, f x = coset p g := by
    obtain ⟨y, hy⟩ := lower_dvd g
    exact ⟨(y : ZMod p) / g.val 0 0, (hf _ g hy).mpr (div_mul_cancel₀ _ ha).symm⟩
  split_ifs with hd
  · have hsurj : Function.Surjective f := by
      intro u
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
      apply cover g
      intro ha
      have hc : (g.val 1 0 : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
          (dvd_trans (by exact_mod_cast hd : (p : ℤ) ∣ N) (lower_dvd g))
      have hdet : (g.val.val.det : ZMod p) = 1 := by rw [g.val.property, Int.cast_one]
      rw [det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_mul, ha, hc,
        zero_mul, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card, ZMod.card]
  · have hn : (N : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N p).mp hd
    let t := -(N : ZMod p)⁻¹
    let e := exceptional N t.val
    have he : (e.val 0 0 : ZMod p) = 0 := by
      change ((1 + (N : ℤ) * (t.val : ℤ) : ℤ) : ZMod p) = 0
      rw [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val]
      simp [t, hn]
    have hex (g : Gamma0 N) : coset p e = coset p g ↔ (g.val 0 0 : ZMod p) = 0 := by
      obtain ⟨y, hy⟩ := lower_dvd g
      have hc : e.val 1 0 = (N : ℤ) * 1 := (mul_one _).symm
      rw [coset_eq_iff hN e g hc hy, he, zero_mul, Int.cast_one, one_mul, eq_comm]
    have hne (x : ZMod p) : coset p e ≠ f x := by
      intro hx
      have hx' := (hex (affine N x.val)).mp hx
      change ((1 : ℤ) : ZMod p) = 0 at hx'
      exact one_ne_zero (by rwa [Int.cast_one] at hx')
    let F : Option (ZMod p) → Fiber N p := fun o => o.elim (coset p e) f
    have hbij : Function.Bijective F := by
      constructor
      · rintro (_ | x) (_ | y) h
        · rfl
        · exact (hne y h).elim
        · exact (hne x h.symm).elim
        · exact congrArg some (hinj h)
      · intro u
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
        by_cases ha : (g.val 0 0 : ZMod p) = 0
        · exact ⟨none, (hex g).mpr ha⟩
        · obtain ⟨x, hx⟩ := cover g ha
          exact ⟨some x, hx⟩
    rw [← Nat.card_eq_of_bijective F hbij, Nat.card_eq_fintype_card, Fintype.card_option,
      ZMod.card]

private lemma index_step {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) :
    (Gamma0 (p * N)).index = (if p ∣ N then p else p + 1) * (Gamma0 N).index := by
  have hle : Gamma0 (N * p) ≤ Gamma0 N := by
    intro g hg
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _ :
      (N : ℤ) ∣ ((N * p : ℕ) : ℤ)) (lower_dvd ⟨g, hg⟩)
  rw [Nat.mul_comm p N, ← Subgroup.relIndex_mul_index hle, ← fiber_card hN hp]
  rfl

private lemma normalized_index (N : ℕ) (hN : N ≠ 0) :
    ((Gamma0 N).index : ℚ) / N = ∏ r ∈ N.primeFactors, (1 + 1 / (r : ℚ)) := by
  induction N using induction_on_primes with
  | zero => exact (hN rfl).elim
  | one =>
    have htop : Gamma0 1 = ⊤ := by
      ext g
      simp [eq_iff_true_of_subsingleton]
    simp [htop]
  | prime_mul p N hp ih =>
    have hn := right_ne_zero_of_mul hN
    have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hn' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [index_step hp hn, Nat.primeFactors_mul hp.ne_zero hn, hp.primeFactors,
      Finset.singleton_union]
    split_ifs with hd
    · rw [Finset.insert_eq_of_mem (hp.mem_primeFactors hd hn), ← ih hn, Nat.cast_mul,
        Nat.cast_mul]
      field_simp
    · have hmem : p ∉ N.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
      rw [Finset.prod_insert hmem, ← ih hn, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_mul]
      field_simp

end OMA.S_mo_77413

open OMA.S_mo_77413

theorem OMA.solution : type_of% @OMA.S_mo_77413.main := by
  intro N hN
  refine ⟨normalized_index N hN, ?_⟩
  intro p q hp hq hpq hpn hqn
  have : NeZero N := ⟨hN⟩
  have hi : 0 < (Gamma0 N).index :=
    Nat.pos_of_ne_zero (Gamma0 N).index_ne_zero_of_finite
  rw [index_step hp hN, index_step hq hN, if_neg hpn, if_neg hqn]
  constructor
  · exact Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hpq) hi
  · have hp' : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq.pos
    have hn' : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hi' : (0 : ℚ) < (Gamma0 N).index := by exact_mod_cast hi
    have hpq' : (p : ℚ) < q := by exact_mod_cast hpq
    push_cast
    rw [div_lt_div_iff₀ (mul_pos hq' hn') (mul_pos hp' hn')]
    linear_combination ((Gamma0 N).index * (N : ℚ)) * hpq'
