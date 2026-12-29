import OMAReductions.R_wp_de_polignac_s_conjecture_R2_H1_R1

-- Reduction wp-de-polignac-s-conjecture.R2.H1.R1.H1.R1 of step wp-de-polignac-s-conjecture.R2.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R1

/- Use disjoint intervals [X,2X) with z = 2^m and 4X = z^3.
The score of a count is m^2 times its proportion in the interval.
The bounds below are for the mean score over the first N scales
starting at m = 6. No estimate on an individual scale is assumed.

The finite product C accounts for coincidences of the two excluded
residue classes at odd primes dividing the shift. See correction. -/

/-- Lower bound for the mean number of rough pairs after rescaling.
Both least prime factors must be at least z. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 300 → Even d →
  let C := ∏ p ∈ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ p ∣ d),
    ((p:ℚ)-1) / ((p:ℚ)-2)
  let rough := fun i : ℕ =>
    let m := i+6
    let z := 2^m
    let X := 2^(3*m-2)
    let S := (Finset.Ico X (2*X)).filter fun n =>
      z ≤ n.minFac ∧ z ≤ (n+d).minFac
    (m:ℚ)^2 * S.card / X
  ∀ N : ℕ, 4*C*N ≤ 5 * ∑ i ∈ Finset.range N, rough i

/-- Upper bound for the mean incidence score of distinct prime
products with a rough translate. L counts the forward translate
and R the backward translate. Each product uses a < b. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 300 → Even d →
  let C := ∏ p ∈ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ p ∣ d),
    ((p:ℚ)-1) / ((p:ℚ)-2)
  let loss := fun i : ℕ =>
    let m := i+6
    let z := 2^m
    let X := 2^(3*m-2)
    let P := (Finset.Ico z (z^2)).filter Nat.Prime
    let T := (P ×ˢ P).filter fun u => u.1 < u.2
    let L := T.filter fun u =>
      X ≤ u.1*u.2 ∧ u.1*u.2 < 2*X ∧ z ≤ (u.1*u.2+d).minFac
    let R := T.filter fun u =>
      X+d ≤ u.1*u.2 ∧ u.1*u.2 < 2*X+d ∧ z ≤ (u.1*u.2-d).minFac
    (m:ℚ)^2 * ((L.card:ℚ)+R.card) / X
  ∀ N : ℕ, 4 * (∑ i ∈ Finset.range N, loss i) ≤ 3*C*N

/-- A third prime factor would put n at or above the cube threshold. -/

lemma rough_split {z n : ℕ} (hn : 1 < n) (hl : z ≤ n.minFac)
    (hu : n < z^3) (hc : ¬ n.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ z ≤ a ∧ a ≤ b ∧ n = a*b := by
  let a := n.minFac
  let b := n / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hb : a ≤ b := Nat.minFac_le_div (by omega) hc
  have he : a*b = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hb0 : 2 ≤ b := ha.two_le.trans hb
  refine ⟨a,b,ha,?_,hl,hb,he.symm⟩
  by_contra hn'
  have hbp := Nat.minFac_prime (show b ≠ 1 by omega)
  have hd : b.minFac ∣ n := by
    rw [← he]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
  have hle : z ≤ b.minFac := hl.trans (Nat.minFac_le_of_dvd hbp.two_le hd)
  have hs : z^2 ≤ b := (Nat.pow_le_pow_left hle _).trans
    (Nat.minFac_sq_le_self (by omega) hn')
  have hh : z^3 ≤ n := by
    rw [pow_succ',← he]
    exact Nat.mul_le_mul hl hs
  exact hu.not_ge hh

lemma room (m d : ℕ) (hm : 6 ≤ m) (hd : d ≤ 300) :
    let X := 2^(3*m-2)
    300 < X ∧ 2^m ≤ X ∧ 2*X+d < (2^m)^3 := by
  intro X
  have hX : 300 < X := by
    have hh := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 9 ≤ 3*m-2 by omega)
    exact lt_of_lt_of_le (by decide : (300:ℕ) < 2^9) hh
  have he : ((2:ℕ)^m)^3 = X*4 := by
    rw [← pow_mul,show m*3=3*m-2+2 by omega,pow_add]
    rfl
  exact ⟨hX,Nat.pow_le_pow_right (by decide) (by omega : m ≤ 3*m-2),by omega⟩

lemma narrow {z n : ℕ} (hn : 1 < n) (hl : z ≤ n.minFac)
    (hu : n < z^3) (hc : ¬ n.Prime) :
    let P := (Finset.Ico z (z^2)).filter Nat.Prime
    (∃ a : ℕ, a < z^2 ∧ n = a*a) ∨
      ∃ u ∈ (P ×ˢ P).filter (fun u => u.1 < u.2), n = u.1*u.2 := by
  intro P
  obtain ⟨a,b,ha,hb,hza,hab,h⟩ := rough_split hn hl hu hc
  have hbu : b < z^2 := by
    by_contra! hle
    apply hu.not_ge
    rw [pow_succ',h]
    exact Nat.mul_le_mul hza hle
  rcases hab.eq_or_lt with he|hlt
  · exact Or.inl ⟨b,hbu,by rw [h,he]⟩
  have ha' : a ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hza,hlt.trans hbu⟩,ha⟩
  have hb' : b ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hza.trans hab,hbu⟩,hb⟩
  exact Or.inr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha',hb'⟩,hlt⟩,h⟩

/-- Remove products in both orientations. An overlap may be charged
twice. The only remaining composite endpoints are prime squares,
which are covered by two images of the first z^2 integers. -/

lemma incidence (z X d : ℕ) (hx : 1 < X) (hu : 2*X+d < z^3) :
  let S := (Finset.Ico X (2*X)).filter fun n =>
    z ≤ n.minFac ∧ z ≤ (n+d).minFac
  let P := (Finset.Ico z (z^2)).filter Nat.Prime
  let T := (P ×ˢ P).filter fun u => u.1 < u.2
  let L := T.filter fun u =>
    X ≤ u.1*u.2 ∧ u.1*u.2 < 2*X ∧ z ≤ (u.1*u.2+d).minFac
  let R := T.filter fun u =>
    X+d ≤ u.1*u.2 ∧ u.1*u.2 < 2*X+d ∧ z ≤ (u.1*u.2-d).minFac
  let G := (Finset.Ico X (2*X)).filter fun n => n.Prime ∧ (n+d).Prime
  S.card ≤ G.card + L.card + R.card + 2*z^2 := by
  intro S P T L R G
  let A := L.image (fun u => u.1*u.2)
  let B := R.image (fun u => u.1*u.2-d)
  let C := (Finset.range (z^2)).image (fun a => a*a)
  let D := (Finset.range (z^2)).image (fun a => a*a-d)
  have cover : S ⊆ G ∪ A ∪ B ∪ C ∪ D := by
    intro n hn
    obtain ⟨hm,h0,h1⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hm
    simp only [Finset.mem_union]
    by_cases hp : n.Prime
    · by_cases hpd : (n+d).Prime
      · exact .inl (.inl (.inl (.inl (Finset.mem_filter.mpr ⟨hm,hp,hpd⟩))))
      rcases narrow (z := z) (n := n+d) (by omega) h1 (by omega) hpd with ⟨a,ha,h⟩|⟨u,ht,h⟩
      · exact .inr (Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,by omega⟩)
      · have hr : u ∈ R := by
          refine Finset.mem_filter.mpr ⟨ht,?_,?_,?_⟩
          · omega
          · omega
          · rwa [show u.1*u.2-d = n by omega]
        exact .inl (.inl (.inr (Finset.mem_image.mpr ⟨u,hr,by omega⟩)))
    · rcases narrow (z := z) (n := n) (by omega) h0 (by omega) hp with ⟨a,ha,h⟩|⟨u,ht,h⟩
      · exact .inl (.inr (Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,h.symm⟩))
      · have hl : u ∈ L := by
          refine Finset.mem_filter.mpr ⟨ht,?_,?_,?_⟩ <;> rwa [← h]
        exact .inl (.inl (.inl (.inr (Finset.mem_image.mpr ⟨u,hl,h.symm⟩))))
  have a : A.card ≤ L.card := Finset.card_image_le
  have b : B.card ≤ R.card := Finset.card_image_le
  have c : C.card ≤ z^2 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have e : D.card ≤ z^2 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have h := Finset.card_le_card cover
  have i := Finset.card_union_le G A
  have j := Finset.card_union_le (G ∪ A) B
  have k := Finset.card_union_le (G ∪ A ∪ B) C
  have l := Finset.card_union_le (G ∪ A ∪ B ∪ C) D
  omega

lemma weight (d m X : ℕ) (hX : 2^m ≤ X) :
    let G := (Finset.Ico X (2*X)).filter fun n => n.Prime ∧ (n+d).Prime
    (G.card:ℝ) * ((m:ℝ)/(2*X)) ≤
      ∑ p ∈ Finset.Ico X (2*X), if p.Prime ∧ (p+d).Prime then
        ((Nat.log 2 p:ℝ)+1)/p else 0 := by
  intro G
  have eq : (G.card:ℝ) * ((m:ℝ)/(2*X)) = ∑ _p ∈ G, (m:ℝ)/(2*X) := by
    rw [Finset.sum_const,nsmul_eq_mul]
  rw [eq,← Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hx,hp',_⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hx
  have hh : (m:ℝ) ≤ Nat.log 2 p := by
    exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) (hX.trans hlo)
  have hl : (p:ℝ) ≤ 2 * X := by exact_mod_cast hhi.le
  have : 0 < p := hp'.pos
  calc
    _ ≤ (m:ℝ)/p := div_le_div_of_nonneg_left (by positivity) (by positivity) hl
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)

/-- Allowing 2 z^2 extra points costs a summable error once we
divide the scores by m to obtain the harmonic comparison. -/

lemma price (m X G : ℕ) (hz : ((2:ℕ)^m)^3 = 4*X) :
    20 * ((m:ℝ)^2 * ((G:ℝ)+2*((2:ℝ)^m)^2) / X) =
      m * (40 * ((G:ℝ)*((m:ℝ)/(2*X))) + 160*((m:ℝ)*(1/2:ℝ)^m)) := by
  have he : ((2:ℝ)^m)^3 = 4*(X:ℝ) := by exact_mod_cast hz
  have hx : (X:ℝ) = ((2:ℝ)^m)^3/4 := by linarith only [he]
  rw [hx,div_pow]
  field_simp
  ring

/-- The net score in each interval is paid for by the target
weight plus the square correction. This uses neither mean bound. -/

lemma accounting (d m : ℕ) (hd : d ≤ 300) (hm : 6 ≤ m) :
  let z := 2^m
  let X := 2^(3*m-2)
  let S := (Finset.Ico X (2*X)).filter fun n =>
    z ≤ n.minFac ∧ z ≤ (n+d).minFac
  let P := (Finset.Ico z (z^2)).filter Nat.Prime
  let T := (P ×ˢ P).filter fun u => u.1 < u.2
  let L := T.filter fun u =>
    X ≤ u.1*u.2 ∧ u.1*u.2 < 2*X ∧ z ≤ (u.1*u.2+d).minFac
  let R := T.filter fun u =>
    X+d ≤ u.1*u.2 ∧ u.1*u.2 < 2*X+d ∧ z ≤ (u.1*u.2-d).minFac
  20 * ((((m:ℚ)^2 * S.card / X : ℚ) : ℝ) -
    (((m:ℚ)^2 * ((L.card:ℚ)+R.card) / X : ℚ) : ℝ)) ≤
    (m:ℝ) * (40 * (∑ p ∈ Finset.Ico X (2*X), if p.Prime ∧ (p+d).Prime then
      ((Nat.log 2 p:ℝ)+1)/p else 0) + 160*((m:ℝ)*(1/2:ℝ)^m)) := by
  intro z X S P T L R
  let G := (Finset.Ico X (2*X)).filter fun n => n.Prime ∧ (n+d).Prime
  have h := room m d hm hd
  have hx : 300 < X := h.1
  have hz : z^3 = 4*X := by
    dsimp [z,X]
    rw [← pow_mul,show m*3=2+(3*m-2) by omega,pow_add]
    rfl
  have hc : S.card ≤ G.card + L.card + R.card + 2*z^2 := incidence z X d (by omega) h.2.2
  have hc' : (S.card:ℝ) ≤ (G.card:ℝ) + L.card + R.card + 2*(z:ℝ)^2 := by exact_mod_cast hc
  have ht : (S.card:ℝ) - (L.card + (R.card:ℝ)) ≤ (G.card:ℝ) + 2*((2:ℝ)^m)^2 := by
    dsimp [z] at hc'
    push_cast at hc'
    linarith only [hc']
  push_cast
  rw [← sub_div,← mul_sub]
  calc
    _ ≤ 20 * ((m:ℝ)^2 * ((G.card:ℝ)+2*((2:ℝ)^m)^2) / X) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
    _ = _ := price m X G.card hz
    _ ≤ _ := by
      have hw := weight d m X h.2.1
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hw (by norm_num)) le_rfl) (by positivity)

lemma residue_count (p d : ℕ) (hp : 3 ≤ p) :
    ((Finset.range p).filter fun a => ¬ p ∣ a ∧ ¬ p ∣ a+d).card =
      if p ∣ d then p-1 else p-2 := by
  have hr : d % p < p := Nat.mod_lt d (by omega)
  have zero (a : ℕ) (ha : a < p) : p ∣ a ↔ a = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt ha]
  have hit (a : ℕ) (ha : a < p) : p ∣ a+d ↔ p ∣ a+d%p := by
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
  by_cases hd : p ∣ d
  · have e : ((Finset.range p).filter fun a => ¬ p ∣ a ∧ ¬ p ∣ a+d) =
        (Finset.range p).erase 0 := by
      ext a
      rw [Finset.mem_filter,Finset.mem_erase,Finset.mem_range]
      by_cases ha : a < p
      · rw [hit a ha,Nat.mod_eq_zero_of_dvd hd,add_zero,zero a ha]
        simp [ha]
      · simp [ha]
    rw [e,if_pos hd,Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]
  · have hpos : 0 < d%p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd)
    have hz (a : ℕ) (ha : a < p) : p ∣ a+d%p ↔ a = p-d%p := by
      constructor
      · rintro ⟨b,hb⟩
        have hl : b < 2 := by
          by_contra! he
          have := Nat.mul_le_mul_left p he
          omega
        interval_cases b <;> simp at hb <;> omega
      · intro h
        exact ⟨1, by omega⟩
    have e : ((Finset.range p).filter fun a => ¬ p ∣ a ∧ ¬ p ∣ a+d) =
        ((Finset.range p).erase 0).erase (p-d%p) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_range]
      by_cases ha : a < p
      · rw [hit a ha,hz a ha,zero a ha]
        tauto
      · simp [ha]
    have incl : p-d%p ∈ (Finset.range p).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩
    rw [e,if_neg hd,Finset.card_erase_of_mem incl,
      Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]
    omega

/-- Compare the number of allowed residues to that at shift two,
one odd prime at a time. -/

lemma correction (d : ℕ) :
  let C := ∏ p ∈ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ p ∣ d),
    ((p:ℚ)-1) / ((p:ℚ)-2)
  C = ∏ p ∈ (Finset.Icc 3 d).filter Nat.Prime,
    ((((Finset.range p).filter fun a => ¬ p ∣ a ∧ ¬ p ∣ a+d).card : ℚ) /
     (((Finset.range p).filter fun a => ¬ p ∣ a ∧ ¬ p ∣ a+2).card : ℚ)) := by
  intro C
  have e : ((Finset.Icc 3 d).filter (fun p => p.Prime ∧ p ∣ d)) =
      ((Finset.Icc 3 d).filter Nat.Prime).filter fun p => p ∣ d := by
    ext p
    simp only [Finset.mem_filter,and_assoc]
  unfold C
  rw [e,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have h2 : ¬ p ∣ 2 := fun hd => (Nat.le_of_dvd (by decide) hd).not_gt (by omega)
  rw [residue_count p d h,residue_count p 2 h,if_neg h2]
  split
  · rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_sub (by omega : 2 ≤ p)]
    norm_num
  · rw [div_self]
    exact_mod_cast (by omega : p-2 ≠ 0)

lemma local_weight (d : ℕ) :
  let C := ∏ p ∈ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ p ∣ d),
    ((p:ℚ)-1) / ((p:ℚ)-2)
  1 ≤ C := by
  intro C
  rw [show C = _ from correction d]
  apply Finset.one_le_prod
  intro p hp
  have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have h2 : ¬ p ∣ 2 := fun hd => (Nat.le_of_dvd (by decide) hd).not_gt (by omega)
  rw [residue_count p d h, residue_count p 2 h,if_neg h2]
  have hpos : (0:ℚ) < ((p-2:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < p-2)
  rw [le_div_iff₀ hpos,one_mul]
  exact_mod_cast (by split <;> omega : p-2 ≤ if p ∣ d then p-1 else p-2)

/-- Combine the rational mean estimates. After multiplying by 20,
the difference of their two thresholds is at least one. -/

lemma mean_net (h1 : H1) (h2 : H2) (d : ℕ) (hd : 0 < d)
    (hd' : d ≤ 300) (he : Even d) :
  let rough := fun i : ℕ =>
    let m := i+6
    let z := 2^m
    let X := 2^(3*m-2)
    let S := (Finset.Ico X (2*X)).filter fun n =>
      z ≤ n.minFac ∧ z ≤ (n+d).minFac
    (m:ℚ)^2 * S.card / X
  let loss := fun i : ℕ =>
    let m := i+6
    let z := 2^m
    let X := 2^(3*m-2)
    let P := (Finset.Ico z (z^2)).filter Nat.Prime
    let T := (P ×ˢ P).filter fun u => u.1 < u.2
    let L := T.filter fun u =>
      X ≤ u.1*u.2 ∧ u.1*u.2 < 2*X ∧ z ≤ (u.1*u.2+d).minFac
    let R := T.filter fun u =>
      X+d ≤ u.1*u.2 ∧ u.1*u.2 < 2*X+d ∧ z ≤ (u.1*u.2-d).minFac
    (m:ℚ)^2 * ((L.card:ℚ)+R.card) / X
  ∀ N : ℕ, (N:ℝ) ≤ ∑ i ∈ Finset.range N, 20 * ((rough i:ℝ) - (loss i:ℝ)) := by
  intro rough loss N
  let C := ∏ p ∈ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ p ∣ d),
    ((p:ℚ)-1) / ((p:ℚ)-2)
  have hb : 1 ≤ C := local_weight d
  have hN : (N:ℚ) ≤ C*N := le_mul_of_one_le_left (by positivity) hb
  have hs : 4*C*N ≤ 5 * ∑ i ∈ Finset.range N, rough i := h1 d hd hd' he N
  have hl : 4 * (∑ i ∈ Finset.range N, loss i) ≤ 3*C*N := h2 d hd hd' he N
  have hsum : (N:ℚ) ≤ ∑ i ∈ Finset.range N, 20 * (rough i - loss i) := by
    rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    linarith only [hN,hs,hl]
  exact_mod_cast hsum

/-- Partial summation turns cumulative control into harmonic
divergence. The nonnegative prefix excess A controls the end term. -/

lemma abel (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ n : ℕ, (n:ℝ) ≤ ∑ i ∈ Finset.range n, ((i:ℝ)+6)*g i) :
    ¬ Summable g := by
  let A := fun n : ℕ => (∑ i ∈ Finset.range n, ((i:ℝ)+6)*g i) - n
  have ha (n : ℕ) : 0 ≤ A n := sub_nonneg.mpr (h n)
  have step (n : ℕ) : A (n+1)/((n:ℝ)+1+6) + 1/((n:ℝ)+6) ≤ A n/((n:ℝ)+6) + g n := by
    have e : A (n+1) = A n + ((n:ℝ)+6)*g n - 1 := by
      unfold A
      rw [Finset.sum_range_succ]
      push_cast
      ring
    calc
      _ ≤ A (n+1)/((n:ℝ)+6) + 1/((n:ℝ)+6) := by
        exact add_le_add (div_le_div_of_nonneg_left (ha _) (by positivity) (by linarith)) le_rfl
      _ = _ := by rw [e]; field_simp; ring
  have est (n : ℕ) :
      A n/((n:ℝ)+6) + (∑ i ∈ Finset.range n, 1/((i:ℝ)+6)) ≤
        ∑ i ∈ Finset.range n, g i := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      push_cast
      linarith only [ih,step n]
  intro hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 6).mp
  apply summable_of_sum_le (c := ∑' i, g i)
  · intro i
    simp only [Pi.zero_apply]
    positivity
  intro s
  let N := s.sup id + 1
  have sub : s ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  push_cast
  calc
    _ ≤ ∑ i ∈ Finset.range N, 1/((i:ℝ)+6) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)
    _ ≤ _ := (le_add_of_nonneg_left (div_nonneg (ha N) (by positivity))).trans
      ((est N).trans (hs.sum_le_tsum _ (fun i _ => hg i)))

/-- Summability is preserved on grouping nonnegative terms
over this disjoint collection of intervals. -/

lemma sum_blocks (f : ℕ → ℝ) (hp : ∀ p, 0 ≤ f p) (hf : Summable f) :
    Summable (fun i : ℕ => ∑ p ∈ Finset.Ico (2^(3*(i+6)-2)) (2*2^(3*(i+6)-2)), f p) := by
  let U := fun i : ℕ => Finset.Ico (2^(3*(i+6)-2)) (2*2^(3*(i+6)-2))
  have sep (i j : ℕ) (h : i < j) : Disjoint (U i) (U j) := by
    apply Finset.disjoint_left.mpr
    intro x hi hj
    have hu := (Finset.mem_Ico.mp hi).2
    have hl := (Finset.mem_Ico.mp hj).1
    have hx : 2*2^(3*(i+6)-2) ≤ (2:ℕ)^(3*(j+6)-2) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact hu.not_ge (hx.trans hl)
  apply summable_of_sum_le (c := ∑' p, f p)
  · intro i
    exact Finset.sum_nonneg fun p _ => hp p
  intro s
  have hd : (s : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact sep i j h
    · exact (sep j i h).symm
  rw [← Finset.sum_biUnion hd]
  exact hf.sum_le_tsum _ (fun p _ => hp p)

lemma divergent (h1 : H1) (h2 : H2) (d : ℕ)
    (hd : 0 < d) (hd' : d ≤ 300) (he : Even d) :
    ¬ Summable (fun p : ℕ => if p.Prime ∧ (p+d).Prime then
      ((Nat.log 2 p:ℝ)+1)/p else 0) := by
  intro hf
  have hs := sum_blocks _ (by intro p; split <;> positivity) hf
  have hg : Summable (fun m : ℕ => (m:ℝ)*(1/2:ℝ)^m) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have hu := (hs.mul_left 40).add (((summable_nat_add_iff 6).mpr hg).mul_left 160)
  refine abel _ ?_ ?_ hu
  · intro i
    apply add_nonneg
    · apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro p _
      split <;> positivity
    · positivity
  · intro n
    apply le_trans (mean_net h1 h2 d hd hd' he n)
    apply Finset.sum_le_sum
    intro i _
    have h := accounting d (i+6) hd' (by omega)
    rw [← show ((i+6:ℕ):ℝ) = (i:ℝ)+6 by push_cast; rfl]
    exact h

theorem main : H1 → H2 → OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 d hd hd' he
  exact divergent h1 h2 d hd hd' he

end OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R1
