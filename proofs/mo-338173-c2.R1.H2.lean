import OMAReductions.R_mo_338173_c2_R1

namespace FermatArithmetic

def rad (a : ℕ) := a.primeFactors.prod id

lemma rad_power {A B : ℕ} (hb : 0 < B)
    (h : ∀ p : ℕ, p.Prime → p ∣ A → p ^ 6 ∣ B) : rad A ^ 6 ≤ B := by
  apply Nat.le_of_dvd hb
  unfold rad
  suffices ∀ s : Finset ℕ, s ⊆ A.primeFactors → (s.prod id) ^ 6 ∣ B from this _ (by rfl)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro hs
    obtain ⟨h1,h2⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨h3,h4,_⟩ := Nat.mem_primeFactors.mp h1
    rw [Finset.prod_insert hp, mul_pow]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (h p h3 h4) (ih h2)
    apply Nat.Coprime.pow
    apply Nat.Coprime.prod_right
    intro q hq
    exact (Nat.coprime_primes h3 (Nat.mem_primeFactors.mp (h2 hq)).1).mpr
      (fun he => hp (he.symm ▸ hq))

lemma rad_bound (n D J G u v m k : ℕ) (hd : 0 < D) (hj : 0 < J) (hg : 0 < G)
    (hu : 0 < u) (hv : 0 < v) (hm : u * J ^ n = m ^ 3) (hk : v * G * D ^ n = k ^ 2) :
    rad (4 * u * (27 * D ^ n) * v) ^ 6 ≤
      (108 * (D * J * G)) ^ 6 * (u ^ 2 * v ^ 3) := by
  apply rad_power (by positivity)
  intro q hq h
  by_cases bad : q ∣ 108 * (D * J * G)
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd bad 6) _
  have hn : ¬ q ∣ 108 ∧ ¬ q ∣ D ∧ ¬ q ∣ J ∧ ¬ q ∣ G := by
    simp only [hq.dvd_mul] at bad
    tauto
  have h4 : ¬ q ∣ 4 := fun h' => hn.1 (h'.trans (by decide))
  have h27 : ¬ q ∣ 27 := fun h' => hn.1 (h'.trans (by decide))
  have hd' : ¬ q ∣ D ^ n := fun h' => hn.2.1 (hq.dvd_of_dvd_pow h')
  have h' : q ∣ u ∨ q ∣ v := by
    simp only [hq.dvd_mul] at h
    tauto
  apply dvd_mul_of_dvd_right
  rcases h' with qu | qv
  · have qm := hq.dvd_of_dvd_pow (hm ▸ dvd_mul_of_dvd_left qu (J ^ n) : q ∣ m ^ 3)
    have ht : q ^ 3 ∣ u := by
      apply ((hq.coprime_iff_not_dvd.mpr hn.2.2.1).pow 3 n).dvd_of_dvd_mul_right
      rw [hm]
      exact pow_dvd_pow_of_dvd qm _
    exact dvd_mul_of_dvd_left (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd ht 2) _
  · have hqk : q ∣ k ^ 2 := by rw [← hk]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left qv _) _
    have ht : q ^ 2 ∣ v := by
      apply ((hq.coprime_iff_not_dvd.mpr hn.2.2.2).pow_left 2).dvd_of_dvd_mul_right
      apply ((hq.coprime_iff_not_dvd.mpr hn.2.1).pow 2 n).dvd_of_dvd_mul_right
      rw [hk]
      exact pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hqk) _
    exact dvd_mul_of_dvd_right (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd ht 3) _

lemma integer_abc (h : OMA.R_mo_338173_c2_R1.H1) :
    ∃ L : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.gcd a b ≤ 108 →
      c ^ 6 ≤ L * rad (a * b * c) ^ 7 := by
  obtain ⟨K,hK,hh⟩ := h (1/6) (by norm_num)
  obtain ⟨M,hM⟩ := exists_nat_ge (K ^ 6)
  refine ⟨108 ^ 6 * M, ?_⟩
  intro a b c ha hb he hg
  let g := Nat.gcd a b
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have da : g ∣ a := Nat.gcd_dvd_left _ _
  have db : g ∣ b := Nat.gcd_dvd_right _ _
  have dc : g ∣ c := he ▸ dvd_add da db
  have hc : 0 < c := by omega
  have hc' := Nat.div_pos (Nat.le_of_dvd hc dc) gp
  have hab : a / g + b / g = c / g := by rw [← Nat.add_div_of_dvd_right da, he]
  have hin := hh _ _ _ (Nat.div_pos (Nat.le_of_dvd ha da) gp)
    (Nat.div_pos (Nat.le_of_dvd hb db) gp) hc' hab (Nat.coprime_div_gcd_div_gcd gp)
  let R := rad (a / g * (b / g) * (c / g))
  change ((c / g : ℕ) : ℝ) ≤ K * (R : ℝ) ^ (1 + 1 / 6 : ℝ) at hin
  have hpow := pow_le_pow_left₀ (by positivity) hin 6
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (1 + 1 / 6 : ℝ) * (↑(6 : ℕ)) = ↑(7 : ℕ) by norm_num, Real.rpow_natCast] at hpow
  have hnat : (c / g) ^ 6 ≤ M * R ^ 7 := by
    exact_mod_cast hpow.trans (mul_le_mul_of_nonneg_right hM (by positivity))
  have hr : R ≤ rad (a * b * c) := by
    apply Nat.le_of_dvd
    · exact Finset.prod_pos fun q hq => (Nat.mem_primeFactors.mp hq).1.pos
    · apply Finset.prod_dvd_prod_of_subset
      exact Nat.primeFactors_mono
        (mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd da) (Nat.div_dvd_of_dvd db))
          (Nat.div_dvd_of_dvd dc)) (by positivity)
  calc
    _ = g ^ 6 * (c / g) ^ 6 := by rw [← mul_pow, Nat.mul_div_cancel' dc]
    _ ≤ 108 ^ 6 * (M * rad (a * b * c) ^ 7) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hg 6)
        (hnat.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hr 7)))
    _ = _ := by ring

end FermatArithmetic

open FermatArithmetic

lemma gcd_small {u d : ℕ} (h : Nat.Coprime u d) : Nat.gcd (4*u) (27*d) ≤ 108 := by
  have h' : Nat.gcd (4*u) (27*d) ∣ Nat.gcd (108*u) (108*d) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (mul_dvd_mul (by decide) dvd_rfl))
      ((Nat.gcd_dvd_right _ _).trans (mul_dvd_mul (by decide) dvd_rfl))
  rw [Nat.gcd_mul_left, h.gcd_eq_one, mul_one] at h'
  exact Nat.le_of_dvd (by decide) h'

lemma signed_sum_bound {u d v L : ℕ} (h : Nat.Coprime u d)
    (abc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.gcd a b ≤ 108 →
      c ^ 6 ≤ L * rad (a * b * c) ^ 7)
    (hu : 0 < u) (hd : 0 < d) (hv : 0 < v)
    (he : 4*u + 27*d = v ∨ 4*u + v = 27*d ∨ 27*d + v = 4*u) :
    max d u ^ 6 ≤ L * rad (4*u * (27*d) * v) ^ 7 := by
  have hg := gcd_small h
  rcases he with e|e|e
  · exact (Nat.pow_le_pow_left (by omega : max d u ≤ v) 6).trans
      (abc _ _ _ (by positivity) (by positivity) e hg)
  · have hg' : Nat.gcd (4*u) v ≤ 108 := by
      apply le_trans _ hg
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (e ▸ dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
    rw [show 4*u * (27*d) * v = 4*u * v * (27*d) by ring]
    exact (Nat.pow_le_pow_left (by omega : max d u ≤ 27*d) 6).trans
      (abc _ _ _ (by positivity) hv e hg')
  · have hg' : Nat.gcd (27*d) v ≤ 108 := by
      apply le_trans _ hg
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity))
        (Nat.dvd_gcd (e ▸ dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_left _ _))
    rw [show 4*u * (27*d) * v = 27*d * v * (4*u) by ring]
    exact (Nat.pow_le_pow_left (by omega : max d u ≤ 4*u) 6).trans
      (abc _ _ _ (by positivity) hv e hg')

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_mo_338173_c2_R1.H2 := by
  intro habc
  obtain ⟨L,abc⟩ := integer_abc habc
  let F := L ^ 6 * (108 ^ 6 * 31 ^ 3) ^ 7
  refine ⟨max 108 F, ?_⟩
  rintro n D J G U V hd hj hg hcop he ⟨m,hm⟩ ⟨k,hk⟩
  have hd' : 0 < D ^ n := by positivity
  have hs : 4*U.natAbs + 27*D^n = V.natAbs ∨ 4*U.natAbs + V.natAbs = 27*D^n ∨
      27*D^n + V.natAbs = 4*U.natAbs := by
    rw [← Nat.cast_pow] at he
    omega
  have hsm : 108 ≤ max 108 F * (D * J * G) ^ 42 :=
    (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hc := hcop.pow_right n
  by_cases hu : U.natAbs = 0
  · rw [hu, Nat.coprime_zero_left] at hc
    omega
  by_cases hv : V.natAbs = 0
  · have eq : 4 * U.natAbs = 27 * D ^ n := by omega
    have hh := gcd_small hc
    rw [eq, Nat.gcd_self] at hh
    omega
  have hu' : 0 < U.natAbs := Nat.pos_of_ne_zero hu
  have hv' : 0 < V.natAbs := Nat.pos_of_ne_zero hv
  have h1 := signed_sum_bound hc abc hu' hd' hv' hs
  have h2 := rad_bound n D J G _ _ m k hd hj hg hu' hv' hm hk
  let H := max (D^n) U.natAbs
  have hH : 0 < H := hd'.trans_le (le_max_left _ _)
  have h3 : V.natAbs ≤ 31 * H := by dsimp [H]; omega
  have h4 := h2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (le_max_right (D^n) U.natAbs) 2) (Nat.pow_le_pow_left h3 3)))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < H^35)
  change H * _ ≤ _
  calc
    _ = (H^6)^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_left h1 6
    _ = L ^ 6 * (rad (4*U.natAbs * (27*D^n) * V.natAbs) ^ 6) ^ 7 := by ring
    _ ≤ _ := Nat.mul_le_mul_left (L^6) (Nat.pow_le_pow_left h4 7)
    _ = F * (D*J*G)^42 * H^35 := by unfold F; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
