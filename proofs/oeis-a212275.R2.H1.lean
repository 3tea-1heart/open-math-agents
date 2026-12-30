import OMAReductions.R_oeis_a212275_R2
import Mathlib

/-!
## A lower bound for the logarithmic root-count sieve

We majorize the local root count by 2 on primes ≡ 1 mod 4 and 0
elsewhere. Its completely multiplicative extension g has a positive
convolution with μρ. We bound the summatory function of g by comparing
to 1 ∗ χ₄ off square multiples, then absorb the contribution of the latter.
A final weighted convolution argument gives the unbounded sequence.
-/

namespace QuadraticRootSieve
open Finset ArithmeticFunction
noncomputable section

private def rho (n d : ℕ) : ℕ :=
  ((Icc 1 d).filter fun t => d ∣ (2 * n * t)^2 + 1).card

private def roots (n d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter fun t => (2 * (n:ZMod d) * t)^2 + 1 = 0

private lemma rho_eq (n d : ℕ) [NeZero d] : rho n d = (roots n d).card := by
  unfold rho
  apply card_bij (fun (t : ℕ) _ => (t:ZMod d))
  · intro t ht
    have h := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, by simpa using (ZMod.natCast_eq_zero_iff _ d).mpr h⟩
  · intro x hx y hy he
    obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp (mem_filter.mp hx).1
    obtain ⟨hy₁,hy₂⟩ := mem_Icc.mp (mem_filter.mp hy).1
    have hx' : ((x-1:ℕ):ZMod d) = (x:ZMod d) - 1 := by rw [Nat.cast_sub hx₁, Nat.cast_one]
    have hy' : ((y-1:ℕ):ZMod d) = (y:ZMod d) - 1 := by rw [Nat.cast_sub hy₁, Nat.cast_one]
    have h := (ZMod.natCast_eq_natCast_iff' (x-1) (y-1) d).mp (by rw [hx',hy',he])
    rw [Nat.mod_eq_of_lt (by omega : x-1<d), Nat.mod_eq_of_lt (by omega : y-1<d)] at h
    omega
  · intro t ht
    let x := if t.val = 0 then d else t.val
    have hx : (x:ZMod d) = t := by
      unfold x
      split_ifs with h
      · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val t, h, Nat.cast_zero]
      · exact ZMod.natCast_zmod_val _
    have hd := NeZero.pos d
    have hval := t.val_lt
    refine ⟨x, mem_filter.mpr ⟨mem_Icc.mpr (by unfold x; split_ifs <;> omega), ?_⟩, hx⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hx]
    exact (mem_filter.mp ht).2

private lemma rho_mul (n : ℕ) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (h : d.Coprime e) :
    rho n (d*e) = rho n d * rho n e := by
  let : NeZero d := ⟨hd⟩
  let : NeZero e := ⟨he⟩
  let E := ZMod.chineseRemainder h
  rw [rho_eq, rho_eq, rho_eq, ← card_product]
  have iff (t : ZMod (d*e)) :
      t ∈ roots n (d*e) ↔ E t ∈ roots n d ×ˢ roots n e := by
    simp only [roots,mem_filter,mem_product,mem_univ,true_and]
    rw [← E.injective.eq_iff]
    simp [Prod.ext_iff, show E 2 = 2 by simp [← one_add_one_eq_two]]
  apply card_bij (fun t _ => E t)
  · exact fun t ht => (iff t).mp ht
  · exact fun _ _ _ _ he => E.injective he
  · intro y hy
    refine ⟨E.symm y, (iff _).mpr ?_, E.apply_symm_apply _⟩
    simpa using hy

private def weight (p : ℕ) : ℝ := if p % 4 = 1 then 2 else 0

private lemma rho_prime (n : ℕ) {p : ℕ} (hp : p.Prime) : (rho n p : ℝ) ≤ weight p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [rho_eq]
  rcases (roots n p).eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,card_empty]
    unfold weight
    split_ifs <;> norm_num
  have he : (2 * (n:ZMod p) * x)^2 = -1 := eq_neg_of_add_eq_zero_left (mem_filter.mp hx).2
  have hn : 2 * (n:ZMod p) ≠ 0 := by
    intro h
    simp [h] at he
  have hp2 : p ≠ 2 := by
    intro h
    have h2 : (2:ZMod p) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff 2 p).mpr (by rw [h])
    exact hn (by rw [h2,zero_mul])
  have hp3 : p % 4 ≠ 3 := by
    intro h
    have hx' : 2 * (n:ZMod p) * x ≠ 0 := by intro h; simp [h] at he
    have hh := ZMod.pow_card_sub_one_eq_one hx'
    rw [show p-1 = 2*(2*(p/4)+1) by omega, pow_mul, he, pow_succ, pow_mul] at hh
    have h2 : (2:ZMod p) = 0 := by
      simp only [neg_sq, one_pow, one_mul] at hh
      linear_combination -hh
    exact hn (by rw [h2,zero_mul])
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  rw [weight, if_pos (show p % 4 = 1 by omega)]
  have hs : roots n p ⊆ {x,-x} := by
    intro y hy
    have hy' : (2 * (n:ZMod p) * y)^2 = -1 := eq_neg_of_add_eq_zero_left (mem_filter.mp hy).2
    rw [mem_insert, mem_singleton]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy'.trans he.symm) with h|h
    · exact Or.inl (mul_left_cancel₀ hn h)
    · exact Or.inr (mul_left_cancel₀ hn (by rw [mul_neg,h]))
  exact_mod_cast (card_le_card hs).trans (show (#{x,-x}) ≤ 2 by simpa using card_insert_le x {-x})

private def countRoots (n : ℕ) : ArithmeticFunction ℕ := ⟨rho n, by simp [rho]⟩

private def f (n : ℕ) : ArithmeticFunction ℝ :=
  (moebius : ArithmeticFunction ℝ).pmul
    (countRoots n : ArithmeticFunction ℝ)

private lemma f_apply (n d : ℕ) : f n d = (moebius d : ℝ) * rho n d := rfl

private lemma mf (n : ℕ) : (f n).IsMultiplicative := by
  apply isMultiplicative_moebius.intCast.pmul
  apply IsMultiplicative.natCast
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨?_, fun hd he h => rho_mul n hd he h⟩
  change rho n 1 = 1
  simp [rho]

private def g : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else (d.primeFactorsList.map weight).prod, by simp⟩

private lemma g_eq {d : ℕ} (h : d ≠ 0) : g d = (d.primeFactorsList.map weight).prod :=
  if_neg h

private lemma g_mul {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) : g (d*e) = g d * g e := by
  rw [g_eq (mul_ne_zero hd he), g_eq hd, g_eq he,
    ((Nat.perm_primeFactorsList_mul hd he).map weight).prod_eq, List.map_append,List.prod_append]

private lemma mg : g.IsMultiplicative :=
  IsMultiplicative.iff_ne_zero.mpr ⟨by simp [g_eq], fun hd he _ => g_mul hd he⟩

private lemma g_prime {p : ℕ} (hp : p.Prime) : g p = weight p := by
  simp [g_eq hp.ne_zero,Nat.primeFactorsList_prime hp]

private lemma g_nonneg (m : ℕ) : 0 ≤ g m := by
  rcases eq_or_ne m 0 with rfl|h
  · simp
  rw [g_eq h]
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  unfold weight
  split_ifs <;> norm_num

private lemma all_nonneg {a : ArithmeticFunction ℝ} (ma : a.IsMultiplicative)
    (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 ≤ a (p^k)) (m : ℕ) : 0 ≤ a m := by
  rcases eq_or_ne m 0 with rfl|hn
  · simp
  rw [IsMultiplicative.multiplicative_factorization a ma hn,Finsupp.prod]
  apply prod_nonneg
  intro p hp
  exact h p (Nat.mem_primeFactors.mp hp).1 _

private lemma gf_nonneg (n m : ℕ) : 0 ≤ (g * f n) m := by
  rw [mul_comm]
  apply all_nonneg ((mf n).mul mg) _ m
  intro p hp k
  cases k with
  | zero => simp [((mf n).mul mg).map_one]
  | succ k =>
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f n a * g b), Nat.sum_divisors_prime_pow hp,
      sum_range_succ', sum_range_succ']
    have hzero : (∑ i ∈ range k, f n (p^(i+1+1)) * g (p^(k+1)/p^(i+1+1))) = 0 := by
      apply sum_eq_zero
      intro i _
      simp [f_apply,moebius_apply_prime_pow hp]
    rw [hzero,zero_add,pow_zero,pow_one,Nat.div_one,(mf n).map_one,one_mul,
      pow_succ, Nat.mul_div_cancel _ hp.pos, g_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero,
      g_prime hp, f_apply, moebius_apply_prime hp]
    push_cast
    linarith [mul_nonneg (g_nonneg (p^k)) (sub_nonneg.mpr (rho_prime n hp))]

private def chi : ArithmeticFunction ℝ :=
  ⟨fun d => if d%4 = 1 then 1 else if d%4 = 3 then -1 else 0, by norm_num⟩

private lemma chi_eq (d : ℕ) : chi d = if d%4 = 1 then 1 else if d%4 = 3 then -1 else 0 := rfl

private lemma chi_mul (d e : ℕ) : chi (d*e) = chi d * chi e := by
  rw [chi_eq,chi_eq,chi_eq,Nat.mul_mod]
  have hd := Nat.mod_lt d (by decide : 0 < 4)
  have he := Nat.mod_lt e (by decide : 0 < 4)
  interval_cases d%4 <;> interval_cases e%4 <;> norm_num

private lemma mchi : chi.IsMultiplicative :=
  ⟨by norm_num [chi_eq], fun _ => chi_mul _ _⟩

private def b : ArithmeticFunction ℝ := (zeta : ArithmeticFunction ℝ) * chi

private lemma mb : b.IsMultiplicative := isMultiplicative_zeta.natCast.mul mchi

private lemma b_nonneg : ∀ m : ℕ, 0 ≤ b m := by
  apply all_nonneg mb
  intro p hp k
  rw [b, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  by_cases h : chi p = -1
  · suffices ∀ l : ℕ, 0 ≤ ∑ i ∈ range l, chi (p^i) ∧ (∑ i ∈ range l, chi (p^i)) ≤ 1 from
      (this _).1
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ']
      simp_rw [pow_succ,chi_mul,h]
      rw [← sum_mul, pow_zero,mchi.map_one]
      constructor <;> linarith
  · have hh : 0 ≤ chi p := by
      rw [chi_eq] at h ⊢
      split_ifs at h ⊢ <;> norm_num at *
    refine sum_nonneg fun i hi => ?_
    clear hi
    induction i with
    | zero => simp [mchi.map_one]
    | succ i ih => rw [pow_succ,chi_mul]; exact mul_nonneg ih hh

private lemma g_le_b {m : ℕ} (hm : Squarefree m) : g m ≤ b m := by
  rw [← mg.prod_primeFactors hm, ← mb.prod_primeFactors hm]
  apply prod_le_prod (fun p _ => g_nonneg _)
  intro p hp
  have pr := (Nat.mem_primeFactors.mp hp).1
  rw [g_prime pr,weight]
  split_ifs with h
  · rw [b, coe_zeta_mul_apply,Nat.Prime.divisors pr]
    simp [Ne.symm pr.ne_one,chi_eq,h]
    norm_num
  · exact b_nonneg _

private lemma sum_chi (m : ℕ) :
    ∑ d ∈ Ioc 0 m, chi d = if m % 4 = 1 ∨ m % 4 = 2 then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le m),ih,chi_eq]
    split_ifs <;> first | omega | norm_num

private lemma sum_b (m : ℕ) : ∑ d ∈ Ioc 0 m, b d ≤ (m : ℝ) := by
  rw [b,sum_Ioc_mul_eq_sum_sum]
  calc
    _ ≤ ∑ _ ∈ Ioc 0 m, (1:ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [natCoe_apply,zeta_apply_ne (mem_Ioc.mp hi).1.ne',Nat.cast_one,one_mul,sum_chi]
      split_ifs <;> norm_num
    _ = _ := by simp

private def W (j : ℕ) := (4*j+1)^2

private lemma W_pos (j : ℕ) : 0 < W j := by unfold W; positivity

private def correction (m j : ℕ) := if W j ∣ m then 4 * g (m / W j) else 0

private lemma corr_nonneg (m j : ℕ) : 0 ≤ correction m j := by
  unfold correction
  split_ifs
  · exact mul_nonneg (by norm_num) (g_nonneg _)
  · exact le_rfl

private lemma pointwise {m N : ℕ} (hm : m ∈ Ioc 0 N) :
    g m ≤ b m + ∑ j ∈ Ioc 0 N, correction m j := by
  by_cases hf : Squarefree m
  · exact (g_le_b hf).trans (le_add_of_nonneg_right (sum_nonneg fun i _ => corr_nonneg _ _))
  rw [Nat.squarefree_iff_prime_squarefree] at hf
  push Not at hf
  obtain ⟨p,hp,hpm⟩ := hf
  have hm0 := (mem_Ioc.mp hm).1
  have hp0 := hp.ne_zero
  have hpp := mul_ne_zero hp0 hp0
  have hm' := Nat.mul_div_cancel' hpm
  have hx : m / (p*p) ≠ 0 := by intro h; rw [h,mul_zero] at hm'; omega
  have hg : g m = (weight p * weight p) * g (m / (p*p)) := by
    conv => lhs; rw [← hm']
    rw [g_mul hpp hx,g_mul hp0 hp0,g_prime hp]
  by_cases h : p%4 = 1
  · have hs : p ≤ N := (Nat.le_of_dvd hm0 (dvd_trans (dvd_mul_right p p) hpm)).trans
      (mem_Ioc.mp hm).2
    have hj : p/4 ∈ Ioc 0 N := mem_Ioc.mpr (by have := hp.two_le; omega)
    have hw : W (p/4) = p*p := by unfold W; rw [show 4*(p/4)+1=p by omega,sq]
    apply le_add_of_nonneg_of_le (b_nonneg _)
    apply le_trans _ (single_le_sum (f := correction m) (fun j _ => corr_nonneg m j) hj)
    rw [correction,hw,if_pos hpm,hg,weight,if_pos h]
    norm_num
  · rw [hg,weight,if_neg h,zero_mul,zero_mul]
    exact add_nonneg (b_nonneg _) (sum_nonneg fun _ _ => corr_nonneg _ _)

private lemma sum_correction (N j : ℕ) :
    ∑ m ∈ Ioc 0 N, correction m j = 4 * ∑ d ∈ Ioc 0 (N / W j), g d := by
  unfold correction
  rw [← sum_filter,mul_sum]
  symm
  have hj := W_pos j
  apply sum_bij (fun d _ => d * W j)
  · intro d hd
    obtain ⟨hpos,h⟩ := mem_Ioc.mp hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hpos hj,(Nat.le_div_iff_mul_le hj).mp h⟩,
      dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hj h
  · intro m hm
    obtain ⟨h,h'⟩ := mem_filter.mp hm
    have he := Nat.div_mul_cancel h'
    have hm' := (mem_Ioc.mp h).1
    have hm0 : 0 < m / W j := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,zero_mul] at he
      omega
    exact ⟨m / W j,mem_Ioc.mpr ⟨hm0, Nat.div_le_div_right (mem_Ioc.mp h).2⟩,he⟩
  · intro d _
    rw [Nat.mul_div_cancel _ hj]

private lemma reciprocal_sum (N : ℕ) (hN : 0 < N) :
    ∑ j ∈ Ioc 0 N, (4:ℝ) / W j ≤ 41/100 - 1/(4*N) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [show Ioc 0 1 = {1} by decide,W]
  | succ N hN ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    rw [W]
    push_cast
    apply (add_le_add_left ih _).trans
    field_simp
    linarith

private lemma sum_g (N : ℕ) : ∑ m ∈ Ioc 0 N, g m ≤ 9/5*(N:ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases Nat.eq_zero_or_pos N with rfl|hN
    · simp
    have hs : (∑ j ∈ Ioc 0 N, (4:ℝ) / W j) ≤ 41/100 :=
      (reciprocal_sum N hN).trans (sub_le_self _ (by positivity))
    calc
      _ ≤ ∑ m ∈ Ioc 0 N, (b m + ∑ j ∈ Ioc 0 N, correction m j) :=
        sum_le_sum fun _ hm => pointwise hm
      _ ≤ (N:ℝ) + ∑ j ∈ Ioc 0 N, (4:ℝ) / W j * (9/5*N) := by
        rw [sum_add_distrib, sum_comm (f := correction)]
        apply add_le_add (sum_b _)
        apply sum_le_sum
        intro j hj
        have h1 : 1 < W j := by
          have h := (mem_Ioc.mp hj).1
          unfold W
          nlinarith
        have hW : (0:ℝ) < W j := by exact_mod_cast W_pos j
        have hdiv : ((N / W j : ℕ):ℝ) ≤ N / (W j : ℝ) :=
          (le_div_iff₀ hW).mpr (by exact_mod_cast Nat.div_mul_le_self N (W j))
        rw [sum_correction]
        calc
          _ ≤ 4 * (9 / 5 * ((N / W j : ℕ):ℝ)) :=
            mul_le_mul_of_nonneg_left (ih _ (Nat.div_lt_self hN h1)) (by norm_num)
          _ ≤ 4 * (9 / 5 * (N / (W j : ℝ))) := by gcongr
          _ = _ := by ring
      _ ≤ _ := by
        rw [← sum_mul]
        nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) N)]

private lemma weighted_aux (N : ℕ) (hN : 0 < N) :
    ∑ d ∈ Ioc 0 N, g d / (d:ℝ) ≤
      9/5 * Real.log N + (∑ d ∈ Ioc 0 N, g d) / N := by
  induction N,hN using Nat.le_induction with
  | base => simp [show Ioc 0 1 = {1} by decide]
  | succ N hN ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _),sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_succ,add_div,
      ← add_assoc]
    apply add_le_add_left
    apply ih.trans
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have hlog : 1 / ((N:ℝ)+1) ≤ Real.log (N+1:ℝ) - Real.log N := by
      rw [← Real.log_div (by positivity) hn.ne']
      apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      exact le_of_eq (by field_simp; ring)
    have h : (∑ d ∈ Ioc 0 N, g d) / N - (∑ d ∈ Ioc 0 N, g d) / ((N:ℝ)+1) ≤
        9/5 * (1 / ((N:ℝ)+1)) := by
      field_simp
      linarith [sum_g N]
    linarith

private lemma weighted_g (N : ℕ) (hN : 0 < N) :
    ∑ d ∈ Ioc 0 N, g d / (d:ℝ) ≤ 9/5 * (Real.log N + 1) := by
  have h := (div_le_iff₀ (show (0:ℝ) < N by positivity)).mpr (sum_g N)
  linarith [weighted_aux N hN]

private def A (n D : ℕ) (x : ℝ) :=
  ∑ d ∈ Ioc 0 D, f n d / d * (x - Real.log d)

private lemma A_diff (n D : ℕ) (x y : ℝ) :
    A n D x - A n D y = (∑ d ∈ Ioc 0 D, f n d / d) * (x-y) := by
  rw [A,A,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

/-- Linear interpolation on the logarithmic scale. -/
private lemma bracket (n D : ℕ) (x : ℝ) (hx : Real.log D ≤ x) (hy : x ≤ Real.log (D+1:ℕ)) :
    ∃ k : ℕ, D ≤ k ∧ A n D x ≤ A n k (Real.log k) := by
  rcases le_total (∑ d ∈ Ioc 0 D, f n d / d) 0 with h|h
  · refine ⟨D,le_rfl,sub_nonpos.mp ?_⟩
    rw [A_diff]
    exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hx)
  · refine ⟨D+1,Nat.le_succ _,?_⟩
    have he : A n (D+1) (Real.log (D+1:ℕ)) = A n D (Real.log (D+1:ℕ)) := by
      simp only [A,sum_Ioc_succ_top (Nat.zero_le D),sub_self,mul_zero,add_zero]
    rw [he,← sub_nonpos,A_diff]
    exact mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hy)

private lemma majorize (n B : ℕ)
    (h : ∀ D : ℕ, B ≤ D → A n D (Real.log D) < 1/2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N m : ℕ, m ∈ Ioc 0 N →
      A n (N/m) (Real.log N - Real.log m) ≤ 1/2 + K * m / N := by
  let L := ∑ d ∈ range B, |A n d (Real.log d)|
  have hL : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨L * B, by positivity, ?_⟩
  intro N m hm
  obtain ⟨hm0,hmN⟩ := mem_Ioc.mp hm
  have hN := hm0.trans_le hmN
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hu : (0:ℝ) < (↑(N/m) : ℝ) := by exact_mod_cast Nat.div_pos hmN hm0
  have h₁ : Real.log (N/m : ℕ) ≤ Real.log N - Real.log m := by
    rw [← Real.log_div hN'.ne' hm'.ne']
    exact Real.log_le_log hu ((le_div_iff₀ hm').mpr (by exact_mod_cast Nat.div_mul_le_self N m))
  have h₂ : Real.log N - Real.log m ≤ Real.log (N/m+1 : ℕ) := by
    rw [← Real.log_div hN'.ne' hm'.ne']
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ hm').mpr
    exact_mod_cast (Nat.lt_mul_div_succ N hm0).le.trans_eq (mul_comm _ _)
  obtain ⟨k,hk,hA⟩ := bracket n (N/m) _ h₁ h₂
  apply hA.trans
  rcases le_or_gt B k with hk'|hk'
  · exact (h k hk').le.trans (le_add_of_nonneg_right (by positivity))
  · have hh : N < B*m := lt_of_not_ge (fun hh => (not_le_of_gt (hk.trans_lt hk'))
      ((Nat.le_div_iff_mul_le hm0).mpr hh))
    have step : L ≤ L * B * m / N := by
      rw [le_div_iff₀ hN',mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh.le) hL
    apply le_add_of_nonneg_of_le (by norm_num)
    exact (le_abs_self _).trans ((single_le_sum (f := fun d => |A n d (Real.log d)|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr hk')).trans step)

private def S (n N : ℕ) :=
  ∑ m ∈ Ioc 0 N, g m / m * A n (N/m) (Real.log N - Real.log m)

private lemma S_eq (n N : ℕ) :
    S n N = ∑ r ∈ Ioc 0 N, (g * f n) r / r * (Real.log N - Real.log r) := by
  unfold S A
  simp only [mul_sum,mul_apply,sum_div,sum_mul]
  rw [sum_sigma',sum_sigma']
  apply sum_bij (fun z _ => ⟨z.1*z.2, z.1, z.2⟩)
  · rintro ⟨m,d⟩ hz
    obtain ⟨hm,hd⟩ := mem_sigma.mp hz
    have hm' := (mem_Ioc.mp hm).1
    obtain ⟨hd',hdm⟩ := mem_Ioc.mp hd
    have hp := Nat.mul_pos hm' hd'
    have h := (Nat.le_div_iff_mul_le hm').mp hdm
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hp, by rw [mul_comm]; exact h⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩
  · rintro ⟨m,d⟩ _ ⟨a,b⟩ _ he
    have h := congrArg (fun w : Σ _ : ℕ, ℕ × ℕ => w.2) he
    have h₁ : m = a := congrArg Prod.fst h
    have h₂ : d = b := congrArg Prod.snd h
    rw [h₁,h₂]
  · rintro ⟨r,m,d⟩ hz
    obtain ⟨hr,hd⟩ := mem_sigma.mp hz
    obtain ⟨hp,hN⟩ := mem_Ioc.mp hr
    obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    change m*d=r at he
    subst r
    have hpos := Nat.pos_of_mul_pos_left hp
    have hm := Nat.pos_of_mul_pos_right hp
    refine ⟨⟨m,d⟩,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hm,?_⟩,mem_Ioc.mpr ⟨hpos,?_⟩⟩,rfl⟩
    · exact (Nat.le_mul_of_pos_right _ hpos).trans hN
    · exact (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hN)
  · rintro ⟨m,d⟩ hz
    obtain ⟨hm,hd⟩ := mem_sigma.mp hz
    have hm' : (0:ℝ) < m := by exact_mod_cast (mem_Ioc.mp hm).1
    have hd' : (0:ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    dsimp
    rw [Nat.cast_mul,Real.log_mul hm'.ne' hd'.ne']
    ring

private lemma S_lower (n N : ℕ) (hN : 0 < N) : Real.log N ≤ S n N := by
  rw [S_eq]
  have h (r : ℕ) (hr : r ∈ Ioc 0 N) :
      0 ≤ (g * f n) r / r * (Real.log N - Real.log r) := by
    obtain ⟨hr₁,hr₂⟩ := mem_Ioc.mp hr
    exact mul_nonneg (div_nonneg (gf_nonneg n _) (by positivity))
      (sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hr₂)))
  simpa [mg.map_one,(mf n).map_one] using single_le_sum h (mem_Ioc.mpr ⟨Nat.one_pos,hN⟩)

private lemma result (n B : ℕ) : ∃ D : ℕ, B ≤ D ∧ 1/2 ≤ A n D (Real.log D) := by
  by_contra! h
  obtain ⟨K,hK,hh⟩ := majorize n B h
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (10+18*K))
  have hN' := (Real.exp_pos _).trans hN
  have hp : 0 < N := by exact_mod_cast hN'
  have hu : S n N ≤ 9/5*(Real.log N + 1)*(1/2) + 9/5*K := by
    calc
      _ ≤ ∑ m ∈ Ioc 0 N, (g m / m * (1/2) + K / N * g m) := by
        apply sum_le_sum
        intro m hm
        have hm₀ : (0:ℝ) < m := by exact_mod_cast (mem_Ioc.mp hm).1
        apply (mul_le_mul_of_nonneg_left (hh N m hm) (div_nonneg (g_nonneg _) hm₀.le)).trans
        exact le_of_eq (by field_simp)
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_mul,← mul_sum]
        apply add_le_add (mul_le_mul_of_nonneg_right (weighted_g N hp) (by norm_num))
        apply (mul_le_mul_of_nonneg_left (sum_g N) (div_nonneg hK hN'.le)).trans
        exact le_of_eq (by field_simp)
  linarith [S_lower n N hp, (Real.lt_log_iff_exp_lt hN').mpr hN]

end
end QuadraticRootSieve

open Finset QuadraticRootSieve

theorem OMA.solution : OMA.R_oeis_a212275_R2.H1 := by
  intro n _ B
  obtain ⟨D,hD,ha⟩ := result n B
  refine ⟨D,hD,ha.trans_eq ?_⟩
  rw [A,show Ioc 0 D = Icc 1 D by ext; simp; omega]
  apply sum_congr rfl
  intro d _
  rw [f_apply,rho]
  ring
