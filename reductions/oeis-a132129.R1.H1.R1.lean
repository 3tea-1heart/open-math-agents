import OMAReductions.R_oeis_a132129_R1

-- Reduction oeis-a132129.R1.H1.R1 of step oeis-a132129.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a132129_R1_H1_R1

open Finset

/- For n ≥ 8, let W consist of the distinct-digit words of length n−1 and X = n^(n−1).
   Swapping nonzero digits shows that all possible leading digits occur equally often.
   Thus the average log of a word is at least log X − 1.

   Split the sum of these logarithms using prime factorization. H1 bounds the part
   from small primes, counted with multiplicity. Each larger prime occurs at most
   once per word. H2 accounts for those with cofactor at least two. The strict
   shortfall leaves positive log mass at cofactor one. -/

/-- A weighted upper bound on divisibility counts for small primes and all their powers. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n →
  let X := n ^ (n - 1)
  let Y := X.sqrt
  let W := (Ico (n ^ (n - 2)) X).filter (fun x => (Nat.digits n x).Nodup)
  (∑ p ∈ (Icc 2 Y).filter Nat.Prime,
    (∑ j ∈ Icc 1 (n * n), ((W.filter (fun x => p ^ j ∣ x)).card : ℝ)) * Real.log p)
    < (W.card : ℝ) * (Real.log X / 2)

/-- An upper bound for the large-prime sum over proper products only. -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n →
  let X := n ^ (n - 1)
  let Y := X.sqrt
  let W := (Ico (n ^ (n - 2)) X).filter (fun x => (Nat.digits n x).Nodup)
  (∑ p ∈ (Ioc Y X).filter Nat.Prime,
    (((Icc 2 Y).filter (fun m => m * p ∈ W)).card : ℝ) * Real.log p)
    ≤ (W.card : ℝ) * (Real.log X / 2 - 1)

lemma small_base (n : ℕ) (hn : 3 < n) (h : n < 8) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits n p).Nodup ∧ (Nat.digits n p).length = n - 1 := by
  interval_cases n
  · refine ⟨19, ?_, ?_, ?_⟩
    · norm_num
    · decide +kernel
    · decide +kernel
  · refine ⟨139, ?_, ?_, ?_⟩
    · norm_num
    · decide +kernel
    · decide +kernel
  · refine ⟨1433, ?_, ?_, ?_⟩
    · norm_num
    · decide +kernel
    · decide +kernel
  · refine ⟨17681, ?_, ?_, ?_⟩
    · norm_num
    · decide +kernel
    · decide +kernel

lemma len_in_interval {n x : ℕ} (hn : 3 < n)
    (hx : x ∈ Ico (n ^ (n - 2)) (n ^ (n - 1))) :
    (Nat.digits n x).length = n - 1 := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hx
  have hb : 1 < n := by omega
  have hz : x ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < n ^ (n - 2)) hl).ne'
  have h₁ := Nat.lt_base_pow_length_digits (b := n) (m := x) hb
  have h₂ := Nat.base_pow_length_digits_le n x hb hz
  have h₃ : n ^ (n - 2) < n ^ (Nat.digits n x).length := lt_of_le_of_lt hl h₁
  have h₄ : n ^ (Nat.digits n x).length < n ^ n := by
    calc
      _ ≤ n * x := h₂
      _ < n * n ^ (n - 1) := Nat.mul_lt_mul_of_pos_left hu (by omega)
      _ = n ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [Nat.pow_lt_pow_iff_right hb] at h₃ h₄
  omega

lemma leading_log_lower (k : ℕ) :
    (k : ℝ) * (Real.log ((k : ℝ) + 1) - 1) ≤ ∑ a ∈ Icc 1 k, Real.log a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hp : 0 < (k : ℝ) + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos
      (div_pos (add_pos hp zero_lt_one) hp)
    rw [Real.log_div (by positivity) hp.ne'] at h
    have ht := mul_le_mul_of_nonneg_right h hp.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at ht
    linarith

lemma leading_bound {n x : ℕ} (hn : 3 < n) (hl : (Nat.digits n x).length = n - 1) :
    (Nat.digits n x).getLastD 0 ∈ Icc 1 (n - 1) ∧
    n ^ (n - 2) * (Nat.digits n x).getLastD 0 ≤ x := by
  have hne : Nat.digits n x ≠ [] := by
    intro h
    rw [h, List.length_nil] at hl
    omega
  have hx : x ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp hne
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  constructor
  · have h0 := Nat.getLast_digit_ne_zero n hx
    have h1 := Nat.digits_lt_base (by omega : 1 < n) (List.getLast_mem hne)
    apply mem_Icc.mpr
    omega
  · have he := congrArg (Nat.ofDigits n) (List.dropLast_append_getLast hne)
    rw [Nat.ofDigits_digits, Nat.ofDigits_append, Nat.ofDigits_singleton,
      List.length_dropLast, hl, Nat.sub_sub] at he
    exact (Nat.le_add_left _ _).trans he.le

lemma into_interval {n x : ℕ} (hn : 3 < n) (hl : (Nat.digits n x).length = n - 1) :
    x ∈ Ico (n ^ (n - 2)) (n ^ (n - 1)) := by
  obtain ⟨ha, hlo⟩ := leading_bound hn hl
  have hu := Nat.lt_base_pow_length_digits (b := n) (m := x) (by omega)
  rw [hl] at hu
  exact mem_Ico.mpr ⟨(Nat.le_mul_of_pos_right _ (mem_Icc.mp ha).1).trans hlo, hu⟩

lemma swap_digits {n a b : ℕ} (hn : 3 < n) (ha : a ∈ Icc 1 (n - 1))
    (hb : b ∈ Icc 1 (n - 1)) (x : ℕ) :
    Nat.digits n (Nat.ofDigits n ((Nat.digits n x).map (Equiv.swap a b))) =
      (Nat.digits n x).map (Equiv.swap a b) := by
  obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
  apply Nat.digits_ofDigits n (by omega)
  · intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    have he' := Nat.digits_lt_base (by omega : 1 < n) he
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro h
    have hx : x ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp (by simpa using h : Nat.digits n x ≠ [])
    rw [List.getLast_map]
    have hs : Equiv.swap a b 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    intro he
    exact Nat.getLast_digit_ne_zero n hx ((Equiv.swap a b).injective (he.trans hs.symm))

lemma fiber_equicard {n a b : ℕ} (hn : 3 < n) (ha : a ∈ Icc 1 (n - 1))
    (hb : b ∈ Icc 1 (n - 1)) :
    let W := (Ico (n ^ (n - 2)) (n ^ (n - 1))).filter (fun x => (Nat.digits n x).Nodup)
    let lead := fun x => (Nat.digits n x).getLastD 0
    (W.filter (fun x => lead x = a)).card = (W.filter (fun x => lead x = b)).card := by
  intro W lead
  let f := fun x => Nat.ofDigits n ((Nat.digits n x).map (Equiv.swap a b))
  have he (x : ℕ) : Nat.digits n (f x) = (Nat.digits n x).map (Equiv.swap a b) :=
    swap_digits hn ha hb x
  have hi (x : ℕ) : f (f x) = x := by
    change Nat.ofDigits n ((Nat.digits n (f x)).map (Equiv.swap a b)) = x
    rw [he, List.map_map]
    simp [Function.comp_def, Nat.ofDigits_digits]
  have hw (x : ℕ) (hx : x ∈ W) : f x ∈ W := by
    obtain ⟨hxI, hxN⟩ := mem_filter.mp hx
    apply mem_filter.mpr
    constructor
    · apply into_interval hn
      rw [he, List.length_map]
      exact len_in_interval hn hxI
    · rw [he]
      exact List.Nodup.map (Equiv.swap a b).injective hxN
  have hl (x : ℕ) : lead (f x) = Equiv.swap a b (lead x) := by
    have hz : Equiv.swap a b 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Nat.ne_of_lt (mem_Icc.mp ha).1)
        (Nat.ne_of_lt (mem_Icc.mp hb).1)
    dsimp only [lead]
    rw [he]
    simpa only [hz] using List.getLastD_map (l := Nat.digits n x) (f := Equiv.swap a b) (a := 0)
  apply card_bij' (fun x _ => f x) (fun x _ => f x)
  · intro x hx
    obtain ⟨hxw, hxlead⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hw x hxw, by rw [hl, hxlead, Equiv.swap_apply_left]⟩
  · intro x hx
    obtain ⟨hxw, hxlead⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hw x hxw, by rw [hl, hxlead, Equiv.swap_apply_right]⟩
  · exact fun x _ => hi x
  · exact fun x _ => hi x

lemma log_average {k : ℕ} {W : Finset ℕ} {g : ℕ → ℕ}
    (hm : ∀ x ∈ W, g x ∈ Icc 1 k)
    (hc : ∀ a ∈ Icc 1 k, (W.filter (fun x => g x = a)).card =
      (W.filter (fun x => g x = 1)).card) :
    (W.card : ℝ) * (Real.log ((k : ℝ) + 1) - 1) ≤ ∑ x ∈ W, Real.log (g x) := by
  let c : ℝ := (W.filter (fun x => g x = 1)).card
  have hf (f : ℕ → ℝ) : (∑ x ∈ W, f (g x)) = c * ∑ a ∈ Icc 1 k, f a := by
    rw [← sum_fiberwise_of_maps_to hm (fun x => f (g x)), mul_sum]
    apply sum_congr rfl
    intro a ha
    calc
      _ = ∑ _x ∈ W.filter (fun x => g x = a), f a := by
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc a ha]
  have h1 := hf (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel] at h1
  rw [h1, hf (fun x => Real.log x), mul_assoc]
  exact mul_le_mul_of_nonneg_left (leading_log_lower k) (by unfold c; positivity)

lemma total_log_lower {n : ℕ} (hn : 3 < n) :
    let X := n ^ (n - 1)
    let W := (Ico (n ^ (n - 2)) X).filter (fun x => (Nat.digits n x).Nodup)
    (W.card : ℝ) * (Real.log X - 1) ≤ ∑ x ∈ W, Real.log x := by
  intro X W
  let g := fun x => (Nat.digits n x).getLastD 0
  let A := n ^ (n - 2)
  have ha : 0 < A := by unfold A; positivity
  have hb (x : ℕ) (hx : x ∈ W) : g x ∈ Icc 1 (n - 1) ∧ A * g x ≤ x :=
    leading_bound hn (len_in_interval hn (mem_filter.mp hx).1)
  have h1 : 1 ∈ Icc 1 (n - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hmean := log_average (k := n-1) (W := W) (g := g)
    (fun x hx => (hb x hx).1) (fun _ h => fiber_equicard hn h h1)
  rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hmean
  have hx : X = A * n := by
    unfold X A
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have he : Real.log X = Real.log A + Real.log n := by
    rw [hx, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  calc
    _ = (∑ _x ∈ W, Real.log A) + (W.card : ℝ) * (Real.log n - 1) := by
      rw [sum_const, nsmul_eq_mul, he]
      ring
    _ ≤ (∑ _x ∈ W, Real.log A) + ∑ x ∈ W, Real.log (g x) := by gcongr
    _ ≤ _ := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro x hxw
      have hg : 0 < g x := (mem_Icc.mp (hb x hxw).1).1
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by exact_mod_cast (hb x hxw).2)

lemma log_split {x X : ℕ} (hx : x ≠ 0) (hu : x < X) :
    Real.log x =
      ∑ p ∈ (Icc 2 X).filter Nat.Prime, (x.factorization p : ℝ) * Real.log p := by
  have hp : ∀ p ∈ x.primeFactors, 0 < p :=
    fun _ h => (Nat.mem_primeFactors.mp h).1.pos
  calc
    Real.log x = Real.log (∏ p ∈ x.primeFactors, (p : ℝ) ^ x.factorization p) := by
      congr 1
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hx
    _ = ∑ p ∈ x.primeFactors, (x.factorization p : ℝ) * Real.log p := by
      rw [Real.log_prod (fun p h => pow_ne_zero _ (by exact_mod_cast (hp p h).ne'))]
      simp only [Real.log_pow]
    _ = _ := by
      apply sum_subset
      · intro p h
        obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp h
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le,
          le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd) hu.le⟩, hpp⟩
      · intro p h ho
        have hnd : ¬p ∣ x :=
          fun hd => ho (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h).2, hd, hx⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd hnd]

lemma count_powers {n x p : ℕ} (hx : x ≠ 0) (hu : x < n ^ (n - 1))
    (hp : p.Prime) :
    (x.factorization p : ℝ) =
      ∑ j ∈ Icc 1 (n * n), if p ^ j ∣ x then (1 : ℝ) else 0 := by
  have hd := (hp.pow_dvd_iff_le_factorization hx).2 (le_refl (x.factorization p))
  have hbound : x.factorization p ≤ n * n := by
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    calc
      p ^ x.factorization p ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd
      _ ≤ n ^ (n - 1) := hu.le
      _ ≤ (p ^ n) ^ (n - 1) := Nat.pow_le_pow_left (Nat.lt_pow_self hp.one_lt).le _
      _ ≤ p ^ (n * n) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left n (by omega))
  have heq : ((Icc 1 (n * n)).filter (fun j => p ^ j ∣ x)) = Icc 1 (x.factorization p) := by
    ext j
    simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hx]
    omega
  rw [sum_boole, heq, Nat.card_Icc]
  simp

lemma small_mass {n : ℕ} {W : Finset ℕ}
    (hb : ∀ x ∈ W, x ≠ 0 ∧ x < n ^ (n - 1)) (Y : ℕ) :
    (∑ x ∈ W, ∑ p ∈ (Icc 2 Y).filter Nat.Prime,
      (x.factorization p : ℝ) * Real.log p) =
    ∑ p ∈ (Icc 2 Y).filter Nat.Prime,
      (∑ j ∈ Icc 1 (n * n), ((W.filter (fun x => p ^ j ∣ x)).card : ℝ)) * Real.log p := by
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_mul]
  congr 1
  simp_rw [← sum_boole]
  rw [sum_comm (s := Icc 1 (n * n))]
  apply sum_congr rfl
  intro x hx
  exact count_powers (hb x hx).1 (hb x hx).2 (mem_filter.mp hp).2

lemma large_exponent {X x p : ℕ} (hx : x ≠ 0) (hu : x < X)
    (hp : p.Prime) (hy : X.sqrt < p) :
    (x.factorization p : ℝ) = if p ∣ x then 1 else 0 := by
  split_ifs with hd
  · have hl : 1 ≤ x.factorization p :=
      (hp.pow_dvd_iff_le_factorization hx).mp (by simpa)
    have hh : ¬2 ≤ x.factorization p := by
      intro h
      have hd₂ := (hp.pow_dvd_iff_le_factorization hx).mpr h
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd₂
      rw [pow_two] at hle
      exact not_lt_of_ge (hle.trans hu.le) (Nat.sqrt_lt.mp hy)
    rw [show x.factorization p = 1 by omega]
    simp
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

lemma cofactor_count {X p : ℕ} {W : Finset ℕ} (hb : ∀ x ∈ W, x ≠ 0 ∧ x < X)
    (hp : p.Prime) (hy : X.sqrt < p) (hu : p ≤ X) :
    ((W.filter (fun x => p ∣ x)).card : ℝ) =
      (((Icc 2 X.sqrt).filter (fun m => m * p ∈ W)).card : ℝ) +
      if p ∈ W then 1 else 0 := by
  have hy' : 1 ≤ X.sqrt := Nat.le_sqrt.mpr (by rw [one_mul]; exact hp.pos.trans_le hu)
  have he : ((Icc 1 X.sqrt).filter (fun m => m * p ∈ W)).card =
      (W.filter (fun x => p ∣ x)).card := by
    apply card_bij (fun m _ => m * p)
    · intro m hm
      exact mem_filter.mpr ⟨(mem_filter.mp hm).2, dvd_mul_left p m⟩
    · intro m _ m' _ h
      exact Nat.eq_of_mul_eq_mul_right hp.pos h
    · intro x hx
      obtain ⟨hw, hd⟩ := mem_filter.mp hx
      obtain ⟨hx0, hxX⟩ := hb x hw
      have hq := Nat.div_mul_cancel hd
      have hl : 1 ≤ x / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hd) hp.pos
      have hh : x / p ≤ X.sqrt := by
        by_contra h
        have hle : X.sqrt.succ * X.sqrt.succ ≤ x / p * p :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [hq] at hle
        exact (Nat.lt_succ_sqrt X).not_ge (hle.trans hxX.le)
      exact ⟨x / p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hh⟩, by rwa [hq]⟩, hq⟩
  have hi : Icc 1 X.sqrt = insert 1 (Icc 2 X.sqrt) := by
    ext m
    simp only [mem_Icc, mem_insert]
    omega
  rw [← he, ← sum_boole, hi, sum_insert (by simp), sum_boole, one_mul, add_comm]

lemma large_mass {X : ℕ} {W : Finset ℕ} (hb : ∀ x ∈ W, x ≠ 0 ∧ x < X) :
    (∑ x ∈ W, ∑ p ∈ (Ioc X.sqrt X).filter Nat.Prime,
      (x.factorization p : ℝ) * Real.log p) =
    (∑ p ∈ (Ioc X.sqrt X).filter Nat.Prime,
      (((Icc 2 X.sqrt).filter (fun m => m * p ∈ W)).card : ℝ) * Real.log p) +
    ∑ p ∈ ((Ioc X.sqrt X).filter Nat.Prime).filter (fun p => p ∈ W), Real.log p := by
  rw [sum_comm, sum_filter (fun p => p ∈ W), ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi, hpp⟩ := mem_filter.mp hp
  obtain ⟨hy, hu⟩ := mem_Ioc.mp hi
  have h : (∑ x ∈ W, (x.factorization p : ℝ)) =
      ((W.filter (fun x => p ∣ x)).card : ℝ) := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro x hx
    exact large_exponent (hb x hx).1 (hb x hx).2 hpp hy
  rw [← sum_mul, h, cofactor_count hb hpp hy hu, add_mul]
  split_ifs <;> simp

lemma split_mass {n : ℕ} (W : Finset ℕ) (hb : ∀ x ∈ W, x ≠ 0 ∧ x < n ^ (n - 1)) :
    let X := n ^ (n - 1)
    let Y := X.sqrt
    (∑ x ∈ W, Real.log x) =
      (∑ p ∈ (Icc 2 Y).filter Nat.Prime,
        (∑ j ∈ Icc 1 (n * n), ((W.filter (fun x => p ^ j ∣ x)).card : ℝ)) * Real.log p) +
      (∑ p ∈ (Ioc Y X).filter Nat.Prime,
        (((Icc 2 Y).filter (fun m => m * p ∈ W)).card : ℝ) * Real.log p) +
      ∑ p ∈ ((Ioc Y X).filter Nat.Prime).filter (fun p => p ∈ W), Real.log p := by
  intro X Y
  have he : (Icc 2 X).filter Nat.Prime =
      (Icc 2 Y).filter Nat.Prime ∪ (Ioc Y X).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
    have hy : Y ≤ X := Nat.sqrt_le_self X
    by_cases hp : p.Prime
    · have := hp.two_le
      simp only [hp, and_true]
      omega
    · simp [hp]
  have hd : Disjoint ((Icc 2 Y).filter Nat.Prime) ((Ioc Y X).filter Nat.Prime) := by
    apply disjoint_left.mpr
    intro p hl hr
    exact (mem_Ioc.mp (mem_filter.mp hr).1).1.not_ge (mem_Icc.mp (mem_filter.mp hl).1).2
  have hm : ∀ x ∈ W, Real.log x =
      (∑ p ∈ (Icc 2 Y).filter Nat.Prime, (x.factorization p : ℝ) * Real.log p) +
      ∑ p ∈ (Ioc Y X).filter Nat.Prime, (x.factorization p : ℝ) * Real.log p := by
    intro x hx
    rw [log_split (hb x hx).1 (hb x hx).2, he, sum_union hd]
  rw [sum_congr rfl hm, sum_add_distrib, small_mass hb Y, large_mass hb, add_assoc]

theorem main : H1 → H2 → OMA.R_oeis_a132129_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n < 8
  · exact small_base n hn h
  have h8 : 8 ≤ n := by omega
  let X := n ^ (n - 1)
  let Y := X.sqrt
  let W := (Ico (n ^ (n - 2)) X).filter (fun x => (Nat.digits n x).Nodup)
  have hb : ∀ x ∈ W, x ≠ 0 ∧ x < X := by
    intro x hx
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact ⟨(lt_of_lt_of_le (by positivity : 0 < n ^ (n - 2)) hl).ne', hu⟩
  have he := split_mass (n := n) W hb
  by_contra hno
  have hz : ((Ioc Y X).filter Nat.Prime).filter (fun p => p ∈ W) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpr, hw⟩ := mem_filter.mp hp
    obtain ⟨hi, hd⟩ := mem_filter.mp hw
    exact hno ⟨p, (mem_filter.mp hpr).2, hd, len_in_interval hn hi⟩
  dsimp only at he
  rw [hz, sum_empty, add_zero] at he
  have hs := h1 n h8
  have hl := h2 n h8
  dsimp only at hs hl
  have hlow := total_log_lower hn
  dsimp only at hlow
  dsimp only [W, X] at he
  linarith

end OMA.R_oeis_a132129_R1_H1_R1
