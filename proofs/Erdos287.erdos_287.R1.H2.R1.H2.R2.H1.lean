import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1_H2_R2

-- Step Erdos287.erdos_287.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos287.erdos_287.R1.H2.R1.H2.R2
-- Credit: @chrisneeley

namespace OMA.P_Erdos287_erdos_287_R1_H2_R1_H2_R2_H1

open Finset

private def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, e, m, acc =>
    if e = 0 then acc
    else modPowAux fuel (a * a % m) (e / 2) m (if e % 2 = 1 then acc * a % m else acc)

private theorem modPowAux_spec (fuel a e m acc : ℕ) (he : e < 2 ^ fuel) (hacc : acc < m) :
    modPowAux fuel a e m acc = acc * a ^ e % m := by
  induction fuel generalizing a e acc with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [modPowAux, Nat.mod_eq_of_lt hacc]
  | succ fuel ih =>
    unfold modPowAux
    by_cases he0 : e = 0
    · simp [he0, Nat.mod_eq_of_lt hacc]
    · simp only [he0, ↓reduceIte]
      have hm : 0 < m := by omega
      have he2 : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      split_ifs with hodd
      · rw [ih _ _ _ he2 (Nat.mod_lt _ hm)]
        calc
          acc * a % m * (a * a % m) ^ (e / 2) % m
              = (acc * a % m % m) * ((a * a % m) ^ (e / 2) % m) % m := by rw [Nat.mul_mod]
          _ = (acc * a % m) * ((a * a) ^ (e / 2) % m) % m := by rw [Nat.mod_mod, ← Nat.pow_mod]
          _ = acc * a * (a * a) ^ (e / 2) % m := by rw [← Nat.mul_mod]
          _ = acc * a ^ e % m := by
                congr 1
                have hsq : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by
                  rw [← pow_two, ← pow_mul]
                rw [hsq, mul_assoc, ← pow_succ']
                congr 2
                omega
      · rw [ih _ _ _ he2 hacc]
        calc
          acc * (a * a % m) ^ (e / 2) % m
              = (acc % m) * ((a * a % m) ^ (e / 2) % m) % m := by rw [Nat.mul_mod]
          _ = (acc % m) * ((a * a) ^ (e / 2) % m) % m := by rw [← Nat.pow_mod]
          _ = acc * (a * a) ^ (e / 2) % m := by rw [← Nat.mul_mod]
          _ = acc * a ^ e % m := by
                congr 1
                have hsq : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by
                  rw [← pow_two, ← pow_mul]
                rw [hsq]
                congr 2
                omega

private theorem pow_dvd_of_dvd_mul_pow_two {d k s : ℕ} (hk : k % 2 = 1) (hs : 1 ≤ s)
    (hd1 : d ∣ k * 2 ^ s) (hd2 : ¬ d ∣ k * 2 ^ (s - 1)) : 2 ^ s ∣ d := by
  have hk0 : k ≠ 0 := by omega
  have hd0 : d ≠ 0 := by
    intro h0; subst h0
    have hmul : k * 2 ^ s ≠ 0 := mul_ne_zero hk0 (pow_ne_zero s (by decide))
    exact hmul (zero_dvd_iff.mp hd1)
  rw [(Nat.prime_two).pow_dvd_iff_le_factorization hd0]
  by_contra hlt
  push Not at hlt
  apply hd2
  rw [← Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hk0 (pow_ne_zero _ (by decide)))]
  intro q
  by_cases hq2 : q = 2
  · subst hq2
    rw [Nat.factorization_mul hk0 (pow_ne_zero _ (by decide)), Nat.Prime.factorization_pow Nat.prime_two]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    omega
  · have hle := (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hk0 (pow_ne_zero s (by decide)))).mpr hd1 q
    rw [Nat.factorization_mul hk0 (pow_ne_zero s (by decide)),
        Nat.Prime.factorization_pow Nat.prime_two] at hle
    rw [Nat.factorization_mul hk0 (pow_ne_zero (s - 1) (by decide)),
        Nat.Prime.factorization_pow Nat.prime_two]
    simp [Finsupp.single_apply, Ne.symm hq2] at hle ⊢
    exact hle

private theorem proth_prime (k s a : ℕ) (hk0 : 0 < k) (hk_odd : k % 2 = 1) (hs : 1 ≤ s)
    (hks : k < 2 ^ s) (hfuel : k * 2 ^ (s - 1) < 2 ^ 105)
    (hmod : modPowAux 105 a (k * 2 ^ (s - 1)) (k * 2 ^ s + 1) 1 = k * 2 ^ s) :
    (k * 2 ^ s + 1).Prime := by
  set n := k * 2 ^ s + 1 with hn_def
  have h2s : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hn3 : 3 ≤ n := by nlinarith
  have hpow : a ^ (k * 2 ^ (s - 1)) % n = n - 1 := by
    have hspec := modPowAux_spec 105 a (k * 2 ^ (s - 1)) n 1 hfuel (by omega)
    rw [one_mul] at hspec
    rw [← hspec, hmod]
    omega
  by_contra hnp
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hpsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hp_ne2 : p ≠ 2 := by
    intro h2
    have h2dvd : 2 ∣ n := h2 ▸ hpdvd
    have h2pow : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
    have h2mul : 2 ∣ k * 2 ^ s := dvd_mul_of_dvd_right h2pow k
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2mul).mp h2dvd
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : n ∣ a ^ (k * 2 ^ (s - 1)) + 1 := by
    refine ⟨a ^ (k * 2 ^ (s - 1)) / n + 1, ?_⟩
    have hdiv := Nat.div_add_mod (a ^ (k * 2 ^ (s - 1))) n
    rw [mul_add, mul_one]
    omega
  have hpdvd_pow : p ∣ a ^ (k * 2 ^ (s - 1)) + 1 := dvd_trans hpdvd hndvd
  have hcast : ((a ^ (k * 2 ^ (s - 1)) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hpdvd_pow
  push_cast at hcast
  have ha_pow : (a : ZMod p) ^ (k * 2 ^ (s - 1)) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -h
      exact_mod_cast this
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2d
    have hge : 2 ≤ p := hp.two_le
    omega
  have hneg1_ne0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (mul_ne_zero (by omega) (pow_ne_zero _ (by decide)))] at ha_pow
    exact hneg1_ne0 ha_pow.symm
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha0
  have hu_half : u ^ (k * 2 ^ (s - 1)) ≠ 1 := by
    intro h1
    have hval : ((u ^ (k * 2 ^ (s - 1)) : (ZMod p)ˣ) : ZMod p) = 1 := by rw [h1]; rfl
    simp only [Units.val_pow_eq_pow_val, u, Units.val_mk0, ha_pow] at hval
    exact hneg1_ne1 hval
  have hu_full : u ^ (k * 2 ^ s) = 1 := by
    apply Units.ext
    have hexp : k * 2 ^ s = k * 2 ^ (s - 1) * 2 := by
      have : 2 ^ s = 2 ^ (s - 1) * 2 := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
      rw [this, mul_assoc]
    rw [hexp, pow_mul]
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0, ha_pow]
    ring
  have hd1 : orderOf u ∣ k * 2 ^ s := orderOf_dvd_of_pow_eq_one hu_full
  have hd2 : ¬ orderOf u ∣ k * 2 ^ (s - 1) := fun h =>
    hu_half (orderOf_dvd_iff_pow_eq_one.mp h)
  have h2s_dvd : 2 ^ s ∣ orderOf u := pow_dvd_of_dvd_mul_pow_two hk_odd hs hd1 hd2
  have hcard : orderOf u ∣ p - 1 := by
    have := orderOf_dvd_card (x := u)
    rwa [ZMod.card_units] at this
  have h2s_le : 2 ^ s ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) (dvd_trans h2s_dvd hcard)
  have h2s1_le : 2 ^ s + 1 ≤ p := by omega
  have hsq_le : (2 ^ s + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h2s1_le 2
  nlinarith

private theorem pole_m3 {q p : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hp11 : 11 < p) (hqp : q ≤ p)
    (hpole : ∀ p m : ℕ, p.Prime → (4 * q - 1) / p ≤ m →
      (∑ j ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm id / j) < p → ∀ t ∈ T, ¬ p ∣ t) :
    2 * p ∉ T := by
  have hdiv : (4 * q - 1) / p ≤ 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  have hsum : (∑ j ∈ Finset.Icc 1 3, (Finset.Icc 1 3).lcm id / j) = 11 := by decide
  intro hmem
  exact hpole p 3 hp hdiv (by omega) (2 * p) hmem (dvd_mul_left p 2)

private theorem contra_sub {q p : ℕ} {T : Finset ℕ}
    (hq : q ∈ T) (h3q : 3 * q ∈ T)
    (hcov : ∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x + 1 ∈ T)
    (hpp : ∀ p a : ℕ, p.Prime → 1 ≤ a → 2 * q ≤ p ^ a → p ^ a ∉ T)
    (hpole : ∀ p m : ℕ, p.Prime → (4 * q - 1) / p ≤ m →
      (∑ j ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm id / j) < p → ∀ t ∈ T, ¬ p ∣ t)
    (hp : p.Prime) (hr : (2 * p - 1).Prime) (hp11 : 11 < p) (hqp : q < p) (h3 : 2 * p < 3 * q) :
    False := by
  have h1 : 2 * p - 1 ∉ T := by
    have := hpp (2 * p - 1) 1 hr le_rfl (by simp; omega)
    simpa using this
  have h2 : 2 * p ∉ T := pole_m3 hp hp11 (by omega) hpole
  rcases hcov q hq (3 * q) h3q (2 * p - 1) (by omega) (by omega) with hm | hm
  · exact h1 hm
  · have : 2 * p - 1 + 1 = 2 * p := by omega
    rw [this] at hm
    exact h2 hm

private theorem contra_add {q p : ℕ} {T : Finset ℕ}
    (hq : q ∈ T) (h3q : 3 * q ∈ T)
    (hcov : ∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x + 1 ∈ T)
    (hpp : ∀ p a : ℕ, p.Prime → 1 ≤ a → 2 * q ≤ p ^ a → p ^ a ∉ T)
    (hpole : ∀ p m : ℕ, p.Prime → (4 * q - 1) / p ≤ m →
      (∑ j ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm id / j) < p → ∀ t ∈ T, ¬ p ∣ t)
    (hp : p.Prime) (hr : (2 * p + 1).Prime) (hp11 : 11 < p) (hqp : q ≤ p) (h3 : 2 * p < 3 * q) :
    False := by
  have h1 : 2 * p + 1 ∉ T := by
    have := hpp (2 * p + 1) 1 hr le_rfl (by simp; omega)
    simpa using this
  have h2 : 2 * p ∉ T := pole_m3 hp hp11 hqp hpole
  rcases hcov q hq (3 * q) h3q (2 * p) (by omega) h3 with hm | hm
  · exact h2 hm
  · exact h1 hm

private def prothTable : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (15, 8, 171, 5, 5),
  (17, 9, 303, 5, 5),
  (19, 10, 519, 5, 5),
  (20, 11, 645, 7, 11),
  (21, 11, 1365, 17, 23),
  (22, 12, 1041, 5, 5),
  (23, 12, 2205, 11, 11),
  (24, 13, 2139, 11, 5),
  (25, 13, 4629, 7, 5),
  (26, 14, 4455, 7, 13),
  (27, 14, 8235, 7, 19),
  (28, 15, 8205, 11, 7),
  (29, 15, 16647, 5, 5),
  (30, 16, 16575, 7, 19),
  (31, 16, 32865, 11, 11),
  (32, 17, 32823, 5, 5),
  (33, 17, 67869, 7, 5),
  (34, 18, 67095, 11, 17),
  (35, 18, 131247, 7, 5),
  (36, 19, 132111, 11, 5),
  (37, 19, 262245, 19, 7),
  (38, 20, 262425, 11, 7),
  (39, 20, 524955, 7, 7),
  (40, 21, 525063, 5, 5),
  (41, 21, 1049619, 7, 5),
  (42, 22, 1051407, 11, 5),
  (43, 22, 2097705, 7, 7),
  (44, 23, 2097945, 7, 13),
  (45, 23, 4194507, 5, 5),
  (46, 24, 4194915, 7, 11),
  (47, 24, 8389035, 7, 11),
  (48, 25, 8389119, 11, 5),
  (49, 25, 16777539, 7, 5),
  (50, 26, 16777377, 7, 5),
  (51, 26, 33556839, 5, 5),
  (52, 27, 33554511, 7, 5),
  (53, 27, 67109205, 7, 7),
  (54, 28, 67111365, 7, 11),
  (55, 28, 134218701, 5, 5),
  (56, 29, 134219445, 7, 13),
  (57, 29, 268435569, 7, 5),
  (58, 30, 268437957, 7, 5),
  (59, 30, 536872305, 7, 13),
  (60, 31, 536871231, 7, 5),
  (61, 31, 1073742867, 5, 5),
  (62, 32, 1073744553, 17, 5),
  (63, 32, 2147483685, 7, 7),
  (64, 33, 2147484879, 19, 5),
  (65, 33, 4294970955, 7, 7),
  (66, 34, 4294969707, 13, 5),
  (67, 34, 8589934989, 5, 5),
  (68, 35, 8589935397, 5, 5),
  (69, 35, 17179869765, 17, 7),
  (70, 36, 17179871115, 13, 7),
  (71, 36, 34359738621, 5, 5),
  (72, 37, 34359739269, 7, 5),
  (73, 37, 68719477785, 13, 11),
  (74, 38, 68719477389, 5, 5),
  (75, 38, 137438954625, 13, 13),
  (76, 39, 137438954451, 11, 5),
  (77, 39, 274877909805, 7, 7),
  (78, 40, 274877907453, 7, 5),
  (79, 40, 549755820705, 17, 11),
  (80, 41, 549755814213, 5, 5),
  (81, 41, 1099511628609, 11, 5),
  (82, 42, 1099511627877, 7, 5),
  (83, 42, 2199023257719, 5, 5),
  (84, 43, 2199023257731, 7, 5),
  (85, 43, 4398046514121, 7, 5),
  (86, 44, 4398046512405, 17, 29),
  (87, 44, 8796093023271, 5, 5),
  (88, 45, 8796093022425, 7, 7),
  (89, 45, 17592186045315, 11, 11),
  (90, 46, 17592186045189, 5, 5),
  (91, 46, 35184372091947, 7, 5),
  (92, 47, 35184372090597, 5, 5),
  (93, 47, 70368744178005, 19, 11),
  (94, 48, 70368744183255, 17, 11),
  (95, 48, 140737488360105, 17, 11),
  (96, 49, 140737488361869, 11, 5),
  (97, 49, 281474976711249, 7, 5),
  (98, 50, 281474976713247, 11, 5),
  (99, 50, 562949953423959, 5, 5),
  (100, 51, 562949953423761, 13, 5)
]

private def checkProth (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (e, s, k, a1, a2) := t
  let q := 2 ^ e
  let p := k * 2 ^ s + 1
  let r := k * 2 ^ (s + 1) + 1
  decide (0 < k) &&
  decide (k % 2 = 1) &&
  decide (1 ≤ s) &&
  decide (k < 2 ^ s) &&
  decide (11 < p) &&
  decide (q < p) &&
  decide (2 * p < 3 * q) &&
  decide (k * 2 ^ (s - 1) < 2 ^ 105) &&
  decide (k * 2 ^ s < 2 ^ 105) &&
  (modPowAux 105 a1 (k * 2 ^ (s - 1)) p 1 == p - 1) &&
  (modPowAux 105 a2 (k * 2 ^ s) r 1 == r - 1)

private theorem prothTable_ok : prothTable.all checkProth = true := by
  decide +kernel

private theorem proth_entry_contra {e s k a1 a2 : ℕ} {T : Finset ℕ}
    (hmem : (e, s, k, a1, a2) ∈ prothTable)
    (hq : 2 ^ e ∈ T) (h3q : 3 * 2 ^ e ∈ T)
    (hcov : ∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x + 1 ∈ T)
    (hpp : ∀ p a : ℕ, p.Prime → 1 ≤ a → 2 * 2 ^ e ≤ p ^ a → p ^ a ∉ T)
    (hpole : ∀ p m : ℕ, p.Prime → (4 * 2 ^ e - 1) / p ≤ m →
      (∑ j ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm id / j) < p → ∀ t ∈ T, ¬ p ∣ t) :
    False := by
  have hck : checkProth (e, s, k, a1, a2) = true :=
    List.all_eq_true.mp prothTable_ok _ hmem
  simp only [checkProth, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hk_odd⟩, hs⟩, hks⟩, hp11⟩, hqp⟩, h3⟩, hfuel1⟩, hfuel2⟩, hm1⟩, hm2⟩ := hck
  have hp : (k * 2 ^ s + 1).Prime := by
    have hm1' : modPowAux 105 a1 (k * 2 ^ (s - 1)) (k * 2 ^ s + 1) 1 = k * 2 ^ s := by
      simpa using hm1
    exact proth_prime k s a1 hk0 hk_odd hs hks hfuel1 hm1'
  have hr : (k * 2 ^ (s + 1) + 1).Prime := by
    have hks2 : k < 2 ^ (s + 1) := lt_trans hks (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self s))
    have hm2' : modPowAux 105 a2 (k * 2 ^ (s + 1 - 1)) (k * 2 ^ (s + 1) + 1) 1 = k * 2 ^ (s + 1) := by
      simpa using hm2
    exact proth_prime k (s + 1) a2 hk0 hk_odd (by omega) hks2 (by simpa using hfuel2) hm2'
  have hr_eq : 2 * (k * 2 ^ s + 1) - 1 = k * 2 ^ (s + 1) + 1 := by
    have : 2 * (k * 2 ^ s) = k * 2 ^ (s + 1) := by rw [pow_succ]; ring
    omega
  rw [← hr_eq] at hr
  exact contra_sub hq h3q hcov hpp hpole hp hr hp11 hqp h3

private def coveredE : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18] ++ prothTable.map Prod.fst

private theorem all_e_covered : (List.range' 1 100).all (fun e => e ∈ coveredE) = true := by
  decide

end OMA.P_Erdos287_erdos_287_R1_H2_R1_H2_R2_H1

open OMA.P_Erdos287_erdos_287_R1_H2_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R2.H1 := by
  intro e he1 he100 q T hq h3q _ _ _ h2qm h2qp _ hcov hpp hpole
  exfalso
  have hmem_range : e ∈ List.range' 1 100 := by
    rw [List.mem_range']
    exact ⟨e - 1, by omega, by omega⟩
  have hcov_e : e ∈ coveredE := by
    have := List.all_eq_true.mp all_e_covered e hmem_range
    simpa using this
  simp only [coveredE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hcov_e
  rcases hcov_e with hsmall | ⟨⟨e', s, k, a1, a2⟩, hmem, rfl⟩
  · rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2qm (by dsimp [q]; norm_num)
    · exact h2qm (by dsimp [q]; norm_num)
    · exact h2qp (by dsimp [q]; norm_num)
    · exact h2qm (by dsimp [q]; norm_num)
    · exact contra_sub hq h3q hcov hpp hpole (p := 37) (by norm_num) (by norm_num) (by omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
    · exact h2qm (by dsimp [q]; norm_num)
    · exact h2qp (by dsimp [q]; norm_num)
    · exact contra_sub hq h3q hcov hpp hpole (p := 271) (by norm_num) (by norm_num) (by omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
    · exact contra_sub hq h3q hcov hpp hpole (p := 547) (by norm_num) (by norm_num) (by omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
    · exact contra_add hq h3q hcov hpp hpole (p := 1031) (by norm_num) (by norm_num) (by omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
    · exact contra_add hq h3q hcov hpp hpole (p := 2063) (by norm_num) (by norm_num) (by omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
    · exact h2qm (by dsimp [q]; norm_num)
    · exact contra_sub hq h3q hcov hpp hpole (p := 8209) (by norm_num) (by norm_num) (by omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
    · exact contra_sub hq h3q hcov hpp hpole (p := 16417) (by norm_num) (by norm_num) (by omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
    · exact h2qm (by dsimp [q]; norm_num)
    · exact h2qm (by dsimp [q]; norm_num)
  · exact proth_entry_contra hmem hq h3q hcov hpp hpole
