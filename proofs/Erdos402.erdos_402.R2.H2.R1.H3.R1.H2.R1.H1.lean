import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1
-- Credit: @wholien. Cofactor uniqueness lemmas from @YevhenDiachenko0 (#28846).
-- If N ≤ α + 2012 and 2011 * 2012 < α, then s * t ≤ α and α * t < N * s force t ≤ s.
theorem e402c_le (N α s t : ℕ) (hN : N ≤ α + 2012) (hα : 4044120 < α) (hle : s * t ≤ α)
    (h : α * t < N * s) : t ≤ s := by
  by_contra h'
  rcases le_or_gt s 2010 with h4 | h4 <;> nlinarith

theorem e402c_gcd (α β x y : ℕ) (hαβ : Nat.Coprime α β) (hxy : Nat.Coprime x y) (hy : 0 < y)
    (hx : 0 < x) : Nat.gcd (α * x) (β * y) ≤ Nat.gcd α y * Nat.gcd β x := by
  have := Nat.gcd_mul_left_dvd_mul_gcd (β * y) α x
  rw [hαβ.symm.gcd_mul_left_cancel_right y, hxy.symm.gcd_mul_right_cancel_right β,
    Nat.gcd_comm x] at this
  exact Nat.le_of_dvd (by positivity) this

-- For a reduced side α of the pair, both cofactor gcds of α are 1.
theorem e402c_close (N α β x y : ℕ) (hN : N ≤ α + 2012) (hα : 4044120 < α) (hx : 0 < x)
    (hy : 0 < y) (hxy : Nat.Coprime x y) (hαβ : Nat.Coprime α β)
    (ca : α * x < N * Nat.gcd (α * x) (β * y)) (cb : α * y < N * Nat.gcd (α * y) (β * x)) :
    Nat.gcd α y = 1 ∧ Nat.gcd α x = 1 := by
  have h1 := e402c_gcd α β x y hαβ hxy hy hx
  have h2 := e402c_gcd α β y x hαβ hxy.symm hx hy
  have h3 : Nat.gcd α x * Nat.gcd β x ≤ x := hαβ.mul_gcd x ▸ Nat.gcd_le_right _ hx
  have h4 : Nat.gcd α y * Nat.gcd β y ≤ y := hαβ.mul_gcd y ▸ Nat.gcd_le_right _ hy
  have h5 : Nat.gcd α x * Nat.gcd α y ≤ α := hxy.gcd_mul α ▸ Nat.gcd_le_left _ (by omega)
  have e : Nat.gcd α x = Nat.gcd α y := le_antisymm
    (e402c_le N α _ _ hN hα (by linarith) (Nat.lt_of_mul_lt_mul_right (a := Nat.gcd β x)
      (by linarith [Nat.mul_le_mul_left α h3, Nat.mul_le_mul_left N h1])))
    (e402c_le N α _ _ hN hα h5 (Nat.lt_of_mul_lt_mul_right (a := Nat.gcd β y)
      (by linarith [Nat.mul_le_mul_left α h4, Nat.mul_le_mul_left N h2])))
  have hc := hxy.gcd_both α α
  rw [e, Nat.coprime_self] at hc
  exact ⟨hc, e.trans hc⟩

-- Two multipliers d, d' of the same reduced pair (u, v) agree.
theorem e402c_mult (N u v d d' : ℕ) (hd : 0 < d) (hd' : 0 < d') (huv : Nat.Coprime u v)
    (hu : N ≤ u + 2012) (hv : N ≤ v + 2012) (gu : 4044120 < u) (gv : 4044120 < v)
    (c1 : u * d < N * Nat.gcd (u * d) (v * d')) (c2 : v * d' < N * Nat.gcd (v * d') (u * d))
    (c3 : v * d < N * Nat.gcd (v * d) (u * d')) (c4 : u * d' < N * Nat.gcd (u * d') (v * d)) :
    d = d' := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left d' hd)
  simp only [← Nat.mul_assoc, Nat.gcd_mul_right, Nat.mul_lt_mul_right hg] at c1 c2 c3 c4
  have hx := Nat.pos_of_mul_pos_right hd
  have hy := Nat.pos_of_mul_pos_right hd'
  obtain ⟨e1, -⟩ := e402c_close N u v x y hu gu hx hy hxy huv c1 c4
  obtain ⟨-, e2⟩ := e402c_close N v u x y hv gv hx hy hxy huv.symm c3 c2
  have := e402c_gcd u v x y huv hxy hy hx
  rw [e1, e2] at this
  rw [Nat.gcd_comm] at c2
  obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 1 := by constructor <;> nlinarith [Nat.mul_le_mul_left N this]
  rfl

private theorem chosen_prime : Nat.Prime 4439999999987 := by
  have hl : Nat.Prime 9758971 := by norm_num
  apply lucas_primality _ (2 : ZMod 4439999999987)
  · norm_num <;> reduce_mod_char
  intro q hq hd
  rw [show 4439999999987 - 1 = 2 * (109 * (2087 * 9758971)) by rfl,
    hq.dvd_mul, hq.dvd_mul, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 109),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2087),
    Nat.prime_dvd_prime_iff_eq hq hl] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

section
open Finset

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro N hlo hhi A h0 _ _ hlt
  refine ⟨4439999999987, chosen_prime, by omega, by omega, ?_⟩
  have pos (a : ℕ) (ha : a ∈ A) (b : ℕ) : 0 < a.gcd b :=
    Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero fun h => h0 (h ▸ ha))
  have bound (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : a < N * a.gcd b :=
    (Nat.div_lt_iff_lt_mul (pos a ha b)).mp (hlt a ha b hb)
  apply le_trans (b := (Ico (4439999999987 - N) N).card)
  · apply card_le_card_of_injOn fun z : ℕ × ℕ => z.1 / z.1.gcd z.2
    · rintro ⟨a,b⟩ hz
      obtain ⟨hab,hs⟩ := mem_filter.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      have hu := hlt a ha b hb
      have hv := hlt b hb a ha
      rw [Nat.gcd_comm b a] at hv
      dsimp only at hs ⊢
      exact mem_Ico.mpr ⟨by omega, hu⟩
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      obtain ⟨hab,hs⟩ := mem_filter.mp hab
      obtain ⟨hcd,ht⟩ := mem_filter.mp hcd
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨hc,hd⟩ := mem_product.mp hcd
      dsimp only at he hs ht
      have he' : b / a.gcd b = d / c.gcd d := by omega
      have hu := hlt a ha b hb
      have hv := hlt b hb a ha
      rw [Nat.gcd_comm b a] at hv
      have ea := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
      have eb := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
      have ec := Nat.div_mul_cancel (Nat.gcd_dvd_left c d)
      have ed := Nat.div_mul_cancel (Nat.gcd_dvd_right c d)
      rw [← he] at ec
      rw [← he'] at ed
      have eq := e402c_mult N _ _ _ _ (pos a ha b) (pos c hc d)
        (Nat.coprime_div_gcd_div_gcd (pos a ha b)) (by omega) (by omega) (by omega) (by omega)
        (by rw [ea,ed]; exact bound a ha d hd)
        (by rw [ea,ed]; exact bound d hd a ha)
        (by rw [eb,ec]; exact bound b hb c hc)
        (by rw [eb,ec]; exact bound c hc b hb)
      rw [← eq] at ec ed
      exact Prod.ext (ea.symm.trans ec) (eb.symm.trans ed)
  · rw [Nat.card_Ico]; omega

end
