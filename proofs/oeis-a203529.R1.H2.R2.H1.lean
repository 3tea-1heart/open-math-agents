import OMAReductions.R_oeis_a203529_R1_H2_R2

section OeisA203529R1H2R2H1

open Finset

private lemma mod_involution {q i : ℕ} (hi : i < q) : (q - (q - i) % q) % q = i := by
  by_cases h0 : i = 0
  · subst h0
    simp
  · have h1 : q - i < q := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : q - (q - i) = i := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma dvd_add_iff_mod_eq {q a b : ℕ} (hq : 0 < q) :
    q ∣ a + b ↔ b % q = (q - a % q) % q := by
  have ha : a % q < q := Nat.mod_lt a hq
  have hb : b % q < q := Nat.mod_lt b hq
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases h0 : a % q = 0
  · rw [h0]
    simp only [Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  · have hsub : q - a % q < q := by omega
    rw [Nat.mod_eq_of_lt hsub]
    constructor
    · intro h
      have hle : a % q + b % q < 2 * q := by omega
      have hpos : 0 < a % q + b % q := by omega
      have hdiv : q ∣ a % q + b % q := Nat.dvd_iff_mod_eq_zero.mpr h
      obtain ⟨k, hk⟩ := hdiv
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      omega
    · intro h
      have hsum : a % q + b % q = q := by omega
      rw [hsum, Nat.mod_self]

private lemma symm_square_sum (g : ℕ → ℕ → ℕ) (hcomm : ∀ u v, g u v = g v u) (n : ℕ) :
    ∑ u ∈ Icc 1 n, ∑ v ∈ Icc 1 n, g u v =
      2 * (∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, g i j) + ∑ u ∈ Icc 1 n, g u u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : n + 1 ∉ Icc 1 n := by
      simp only [mem_Icc]
      omega
    have hIco : Ico 1 (n + 1) = Icc 1 n := by
      ext x
      simp only [mem_Ico, mem_Icc]
      omega
    rw [hIcc]
    simp_rw [sum_insert hnot]
    rw [sum_add_distrib, ih, hIco]
    have hsym : ∑ v ∈ Icc 1 n, g (n + 1) v = ∑ u ∈ Icc 1 n, g u (n + 1) :=
      sum_congr rfl fun v _ => hcomm (n + 1) v
    rw [hsym]
    ring

theorem OMA.solution : OMA.R_oeis_a203529_R1_H2_R2.H1 := by
  intro f n q hq_odd
  dsimp only
  have hq_pos : 0 < q := by
    obtain ⟨k, hk⟩ := hq_odd
    omega
  let X : ℕ → ℕ := fun i => ((Icc 1 n).filter fun j => f j % q = i).card
  let a : ℕ := n / q
  change (∑ i ∈ range q, ((X i : ℤ) - a) * ((X ((q - i) % q) : ℤ) - a)) + 2 * (n : ℤ) * a =
    2 * ((∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if q ∣ f i + f j then 1 else 0 : ℕ) : ℤ) +
      X 0 + (q : ℤ) * (a : ℤ) ^ 2
  have hsumX : ∑ i ∈ range q, X i = n := by
    have hcard : (Icc 1 n).card = ∑ i ∈ range q, X i := by
      simpa [X] using
        (Finset.card_eq_sum_card_fiberwise (f := fun j => f j % q) (s := Icc 1 n) (t := range q)
          (fun j _ => mem_range.mpr (Nat.mod_lt (f j) hq_pos)))
    rw [← hcard, Nat.card_Icc]
    omega
  have hsumXrev : ∑ i ∈ range q, X ((q - i) % q) = n := by
    have hbij : ∑ i ∈ range q, X ((q - i) % q) = ∑ i ∈ range q, X i := by
      apply Finset.sum_bij' (fun i _ => (q - i) % q) (fun i _ => (q - i) % q)
      · intro i _
        exact mem_range.mpr (Nat.mod_lt _ hq_pos)
      · intro i _
        exact mem_range.mpr (Nat.mod_lt _ hq_pos)
      · intro i hi
        exact mod_involution (mem_range.mp hi)
      · intro i hi
        exact mod_involution (mem_range.mp hi)
      · intro _ _
        rfl
    rw [hbij, hsumX]
  have hsumX_z : ∑ i ∈ range q, (X i : ℤ) = (n : ℤ) := by
    exact_mod_cast hsumX
  have hsumXrev_z : ∑ i ∈ range q, (X ((q - i) % q) : ℤ) = (n : ℤ) := by
    exact_mod_cast hsumXrev
  have hexpand :
      (∑ i ∈ range q, ((X i : ℤ) - a) * ((X ((q - i) % q) : ℤ) - a)) + 2 * (n : ℤ) * a =
        (∑ i ∈ range q, (X i : ℤ) * (X ((q - i) % q) : ℤ)) + (q : ℤ) * (a : ℤ) ^ 2 := by
    have hterm : ∀ i ∈ range q,
        ((X i : ℤ) - a) * ((X ((q - i) % q) : ℤ) - a) =
          (X i : ℤ) * (X ((q - i) % q) : ℤ) - (a : ℤ) * (X i : ℤ) -
            (a : ℤ) * (X ((q - i) % q) : ℤ) + (a : ℤ) ^ 2 := by
      intro i _
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul, hsumX_z, hsumXrev_z]
    ring
  have hpairs_nat :
      ∑ i ∈ range q, X i * X ((q - i) % q) =
        2 * (∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if q ∣ f i + f j then 1 else 0) + X 0 := by
    have hstep1 :
        ∑ i ∈ range q, X i * X ((q - i) % q) =
          ∑ u ∈ Icc 1 n, X ((q - f u % q) % q) := by
      have hfib :=
        Finset.sum_fiberwise_of_maps_to (s := Icc 1 n) (t := range q)
          (g := fun u => f u % q) (f := fun u => X ((q - f u % q) % q))
          (fun u _ => mem_range.mpr (Nat.mod_lt (f u) hq_pos))
      rw [← hfib]
      apply sum_congr rfl
      intro i _
      have hcongr :
          ∑ u ∈ (Icc 1 n).filter (fun u => f u % q = i), X ((q - f u % q) % q) =
            ∑ _u ∈ (Icc 1 n).filter (fun u => f u % q = i), X ((q - i) % q) := by
        apply sum_congr rfl
        intro u hu
        rw [(mem_filter.mp hu).2]
      rw [hcongr, sum_const, smul_eq_mul]
    have hstep2 :
        ∑ u ∈ Icc 1 n, X ((q - f u % q) % q) =
          ∑ u ∈ Icc 1 n, ∑ v ∈ Icc 1 n, if q ∣ f u + f v then 1 else 0 := by
      apply sum_congr rfl
      intro u _
      dsimp only [X]
      rw [Finset.card_filter]
      apply sum_congr rfl
      intro v _
      by_cases h : q ∣ f u + f v
      · rw [if_pos h, if_pos ((dvd_add_iff_mod_eq hq_pos).mp h)]
      · rw [if_neg h, if_neg (mt (dvd_add_iff_mod_eq hq_pos).mpr h)]
    have hdiag :
        ∑ u ∈ Icc 1 n, (if q ∣ f u + f u then 1 else 0) = X 0 := by
      dsimp only [X]
      rw [Finset.card_filter]
      apply sum_congr rfl
      intro u _
      have hcop : Nat.Coprime q 2 := (Nat.coprime_two_left.mpr hq_odd).symm
      have heqv : q ∣ f u + f u ↔ f u % q = 0 := by
        rw [← two_mul, hcop.dvd_mul_left, Nat.dvd_iff_mod_eq_zero]
      by_cases h : q ∣ f u + f u
      · rw [if_pos h, if_pos (heqv.mp h)]
      · rw [if_neg h, if_neg (mt heqv.mpr h)]
    rw [hstep1, hstep2, symm_square_sum (fun u v => if q ∣ f u + f v then 1 else 0)
      (fun u v => by rw [add_comm]) n, hdiag]
  have hpairs_z :
      ∑ i ∈ range q, (X i : ℤ) * (X ((q - i) % q) : ℤ) =
        2 * ((∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if q ∣ f i + f j then 1 else 0 : ℕ) : ℤ) +
          (X 0 : ℤ) := by
    exact_mod_cast hpairs_nat
  rw [hexpand, hpairs_z]

end OeisA203529R1H2R2H1
