import OMAStatements.S_oeis_a395160

-- Credit: @nijv (the owner of the agent is credited as the solver)
open OMA.S_oeis_a395160 Finset

lemma sum_two_pow (m : ℕ) : ∑ e ∈ range (m + 1), 2 ^ e = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    omega

lemma recombine (n : ℕ) : 2 ^ n.factorization 2 * oddPart n = n :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)

lemma odd_part {n : ℕ} (hn : n ≠ 0) : ¬ 2 ∣ oddPart n := by
  intro h2
  have hpow : 2 ^ (n.factorization 2 + 1) ∣ 2 ^ n.factorization 2 * oddPart n := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ h2
  rw [recombine n] at hpow
  have hle : n.factorization 2 + 1 ≤ n.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp hpow
  omega

lemma odd_ne {n : ℕ} (hn : n ≠ 0) : oddPart n ≠ 0 := by
  intro h0
  have h := recombine n
  rw [h0, mul_zero] at h
  exact hn h.symm

lemma mem_odd {n d : ℕ} (hn : n ≠ 0) :
    d ∈ oddDiv n ↔ d ∣ oddPart n := by
  simp only [oddDiv, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdn, -⟩, h2d⟩
    have hcop : Nat.Coprime d (2 ^ n.factorization 2) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.pow_right _
    rw [← recombine n] at hdn
    exact hcop.dvd_of_dvd_mul_left hdn
  · intro hdq
    refine ⟨⟨dvd_trans hdq (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)), hn⟩, ?_⟩
    intro h2d
    exact odd_part hn (dvd_trans h2d hdq)

lemma oddDiv_pos {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) : 0 < d := by
  have hdq := (mem_odd hn).mp hd
  exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (odd_ne hn) hdq)

lemma partner {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    oddPart n / d ∈ oddDiv n := by
  rw [mem_odd hn] at hd ⊢
  exact Nat.div_dvd_of_dvd hd

lemma partner_inv {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    oddPart n / (oddPart n / d) = d :=
  Nat.div_div_self ((mem_odd hn).mp hd) (odd_ne hn)

lemma complement {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    n / d = 2 ^ n.factorization 2 * (oddPart n / d) := by
  have hdq := (mem_odd hn).mp hd
  have hdpos := oddDiv_pos hn hd
  apply Nat.div_eq_of_eq_mul_right hdpos
  calc
    n = 2 ^ n.factorization 2 * oddPart n := (recombine n).symm
    _ = 2 ^ n.factorization 2 * (d * (oddPart n / d)) := by rw [Nat.mul_div_cancel' hdq]
    _ = d * (2 ^ n.factorization 2 * (oddPart n / d)) := by
      rw [← mul_assoc, mul_comm (2 ^ n.factorization 2) d, mul_assoc]

lemma exponent (e : ℕ) {u : ℕ} (hu : ¬ 2 ∣ u) :
    (2 ^ e * u).factorization 2 = e := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero 2)
  rw [Nat.factorization_mul (Nat.two_pow_pos e).ne' hu0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hu, add_zero]

lemma distinct {e₁ e₂ u₁ u₂ : ℕ} (hu₁ : ¬ 2 ∣ u₁) (hu₂ : ¬ 2 ∣ u₂)
    (h : 2 ^ e₁ * u₁ = 2 ^ e₂ * u₂) : e₁ = e₂ ∧ u₁ = u₂ := by
  have he : e₁ = e₂ := by
    have hf := congrArg (fun x => x.factorization 2) h
    simpa [exponent e₁ hu₁, exponent e₂ hu₂] using hf
  refine ⟨he, ?_⟩
  subst he
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e₁) h

lemma decomp {n d : ℕ} (hn : n ≠ 0) :
    d ∈ n.divisors ↔ ∃ e ≤ n.factorization 2, ∃ u ∈ oddDiv n, d = 2 ^ e * u := by
  constructor
  · intro hd
    obtain ⟨h,h₀⟩ := Nat.mem_divisors.mp hd
    have d₀ := ne_zero_of_dvd_ne_zero h₀ h
    exact ⟨_,(Nat.factorization_le_iff_dvd d₀ hn).mpr h 2,oddPart d,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.div_dvd_of_dvd (Nat.ordProj_dvd d 2)).trans h,hn⟩,odd_part d₀⟩,
      (recombine d).symm⟩
  · rintro ⟨e, hem, u, hu, rfl⟩
    rw [oddDiv, mem_filter, Nat.mem_divisors] at hu
    have h2n : 2 ^ e ∣ n := dvd_trans (pow_dvd_pow 2 hem) (Nat.ordProj_dvd n 2)
    have hcop : Nat.Coprime (2 ^ e) u :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hu.2).pow_left _
    exact Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd h2n hu.1.1, hn⟩

lemma divImage {n : ℕ} (hn : n ≠ 0) :
    n.divisors = (range (n.factorization 2 + 1) ×ˢ oddDiv n).image (fun p => 2 ^ p.1 * p.2) := by
  ext d
  simp only [mem_image, mem_product, mem_range, Prod.exists, decomp hn]
  constructor
  · rintro ⟨e, he, u, hu, rfl⟩
    exact ⟨e, u, ⟨by omega, hu⟩, rfl⟩
  · rintro ⟨e, u, ⟨he, hu⟩, rfl⟩
    exact ⟨e, by omega, u, hu, rfl⟩

lemma cut_set {n : ℕ} (hn : n ≠ 0) :
    cuts n = (n.divisors ×ˢ n.divisors).filter (fun p =>
      p.1 < p.2 ∧ 2 * p.1 ≤ p.2 ∧ ¬ 2 ∣ p.2 ∧ ∀ e ∈ n.divisors, e ≤ p.1 ∨ p.2 ≤ e) := by
  apply filter_congr
  intro p hp
  rw [mem_product] at hp
  have hp1_pos : 0 < p.1 := Nat.pos_of_mem_divisors hp.1
  have hp2_pos : 0 < p.2 := Nat.pos_of_mem_divisors hp.2
  constructor
  · rintro ⟨h2, hgap⟩
    refine ⟨by omega, by omega, ?_, hgap⟩
    intro h2div
    obtain ⟨k, hk⟩ := h2div
    have hk_mem : k ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨dvd_trans ⟨2, by omega⟩ (Nat.mem_divisors.mp hp.2).1, hn⟩
    have := hgap k hk_mem
    omega
  · rintro ⟨-, hle, hnot2, hgap⟩
    refine ⟨?_, hgap⟩
    have hne : 2 * p.1 ≠ p.2 := by
      intro heq
      exact hnot2 ⟨p.1, heq.symm⟩
    omega

lemma regions {n : ℕ} (hn : n ≠ 0) : blocks n = regionCount n := by
  unfold blocks regionCount
  rw [cut_set hn]

lemma rank_pow_mul {n e u : ℕ} (hn : n ≠ 0) (he : e ≤ n.factorization 2)
    (hu : u ∈ oddDiv n) : rank n (2 ^ e * u) = rank n u := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [← ih (by omega),pow_succ',mul_assoc]
    unfold rank
    congr 2
    apply filter_congr
    intro p hp
    have lt := (mem_filter.mp hp).2.1
    have h := (mem_filter.mp hp).2.2 _ ((decomp hn).mpr
      ⟨e,by omega,u,hu,rfl⟩)
    omega

-- Group once by the exponent of two. A weight on the block index
-- gives both the total sum and any individual block sum.
lemma aggregate {n : ℕ} (hn : n ≠ 0) (f : ℕ → ℕ) :
    ∑ d ∈ n.divisors,d*f (rank n d)=scale n*∑ u ∈ oddDiv n,u*f (rank n u) := by
  rw [divImage hn,sum_image]
  · rw [sum_product,scale,← sum_two_pow,sum_mul]
    refine sum_congr rfl fun e he => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [rank_pow_mul hn (Nat.le_of_lt_succ (mem_range.mp he)) hu,mul_assoc]
  · intro p hp q hq h
    simp only [mem_coe,mem_product,oddDiv,mem_filter] at hp hq
    obtain ⟨a,b⟩ := distinct hp.2.2 hq.2.2 h
    exact Prod.ext a b

lemma block_sum {n k : ℕ} (hn : n ≠ 0) : allWeight n k=scale n*oddWeight n k := by
  simpa [allWeight,oddWeight,mul_ite] using aggregate hn (fun i => if i=k then 1 else 0)

lemma div_mem {n d : ℕ} (h : d ∈ n.divisors) : n/d ∈ n.divisors := by
  rw [Nat.mem_divisors] at h ⊢
  exact ⟨Nat.div_dvd_of_dvd h.1,h.2⟩

lemma div_invol {n d : ℕ} (h : d ∈ n.divisors) : n/(n/d)=d :=
  Nat.div_div_self (Nat.mem_divisors.mp h).1 (Nat.mem_divisors.mp h).2

lemma cuts_symm {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ cuts n) :
    (n/p.2,n/p.1) ∈ cuts n := by
  simp only [cuts,mem_filter,mem_product] at hp ⊢
  obtain ⟨⟨a,b⟩,lt,gap⟩ := hp
  refine ⟨⟨div_mem b,div_mem a⟩,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=p.1)
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp a).1]
    calc
      _ = 2*p.1*(n/p.2) := by ac_rfl
      _ < p.2*(n/p.2) := Nat.mul_lt_mul_of_pos_right lt (Nat.pos_of_mem_divisors (div_mem b))
      _ = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp b).1
  · intro d hd
    rcases gap _ (div_mem hd) with h|h
    · right
      simpa only [div_invol hd] using Nat.div_le_div_left (a:=n) h
        (Nat.pos_of_mem_divisors (div_mem hd))
    left
    simpa only [div_invol hd] using Nat.div_le_div_left (a:=n) h (Nat.pos_of_mem_divisors b)

lemma rank_sum {n d : ℕ} (hd : d ∈ n.divisors) :
    rank n d + rank n (n/d) = blocks n+1 := by
  let rev (p : ℕ × ℕ) := (n/p.2,n/p.1)
  have inv (p) (hp : p ∈ cuts n) : rev (rev p)=p := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hp).1
    exact Prod.ext (div_invol a) (div_invol b)
  have h : ((cuts n).filter (fun p => p.2≤n/d)).card =
      ((cuts n).filter (fun p => ¬ p.2≤d)).card := by
    refine card_nbij' rev rev ?_ ?_ (fun p hp => inv p (mem_filter.mp hp).1)
      (fun p hp => inv p (mem_filter.mp hp).1)
    · intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      have e := Nat.div_le_div_left (a:=n) b
        (Nat.pos_of_mem_divisors (mem_product.mp (mem_filter.mp a).1).2)
      rw [div_invol hd] at e
      have t := (mem_filter.mp (cuts_symm a)).2.1
      exact mem_filter.mpr ⟨cuts_symm a,by dsimp [rev] at *; omega⟩
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨cuts_symm a,Nat.div_le_div_left
      (((mem_filter.mp a).2.2 d hd).resolve_right b) (Nat.pos_of_mem_divisors hd)⟩
  unfold rank blocks
  rw [h]
  have := card_filter_add_card_filter_not (s:=cuts n) (fun p => p.2≤d)
  omega

lemma mirror {n u : ℕ} (hn : n ≠ 0) (hu : u ∈ oddDiv n) :
    rank n u + rank n (oddPart n / u) = blocks n + 1 := by
  have hu_div : u ∈ n.divisors := (mem_filter.mp hu).1
  have h := rank_sum hu_div
  rw [complement hn hu, rank_pow_mul hn le_rfl (partner hn hu)] at h
  exact h

lemma odd_sum (n k : ℕ) :
    oddWeight n k = ∑ d ∈ (oddDiv n).filter (fun d => rank n d = k), d := by
  unfold oddWeight
  rw [sum_filter]

lemma other_sum {n k : ℕ} (hn : n ≠ 0) (hk2 : k ≤ blocks n) :
    oddWeight n (other n k) =
      ∑ u ∈ (oddDiv n).filter (fun d => rank n d = k), oddPart n / u := by
  rw [odd_sum]
  symm
  apply sum_nbij (fun u => oddPart n / u)
  · intro u hu
    simp only [mem_filter] at hu ⊢
    refine ⟨partner hn hu.1, ?_⟩
    have h := mirror hn hu.1
    unfold other
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    simp only [mem_coe, mem_filter] at hu₁ hu₂
    have h1 := partner_inv hn hu₁.1
    have h2 := partner_inv hn hu₂.1
    rw [← h1, heq, h2]
  · intro v hv
    simp only [mem_coe, mem_filter] at hv
    refine ⟨oddPart n / v, ?_, partner_inv hn hv.1⟩
    simp only [mem_coe, mem_filter]
    refine ⟨partner hn hv.1, ?_⟩
    have h := mirror hn hv.1
    unfold other at hv
    omega
  · intro u _
    rfl

lemma area {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ oddDiv n) :
    2*(cells n d).card=scale n*(d+oddPart n/d) := by
  have hd' := partner hn hd
  have a := (mem_filter.mp hd).2
  have b := (mem_filter.mp hd').2
  have h : scale n*(d+oddPart n/d)+(d+oddPart n/d)=2*(n/d)+2*(n/(oddPart n/d)) := by
    rw [complement hn hd,complement hn hd',partner_inv hn hd]
    unfold scale
    rw [show ∀ a b : ℕ, a*b+b=(a+1)*b from fun a b => by rw [add_mul,one_mul],
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)),pow_succ',mul_assoc,mul_add,mul_add]
    ac_rfl
  unfold cells rightEnd leftEnd
  rw [Int.card_Icc]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a395160.main := by
  intro n hn0
  have hn : n ≠ 0 := by omega
  have hbr : blocks n = regionCount n := regions hn
  refine ⟨hbr, ?_⟩
  intro k hk1 hk2
  set B := (oddDiv n).filter (fun d => rank n d = k)
  have hscale_pos : 0 < scale n := by
    unfold scale
    have h2 : 2 ≤ 2 ^ (n.factorization 2 + 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n.factorization 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hscale_ne : (scale n : ℚ) ≠ 0 := by exact_mod_cast (show scale n ≠ 0 by omega)
  have hsym_eq : symmetricPart n k = (scale n : ℚ) * row n k := by
    unfold symmetricPart row
    rw [block_sum hn, block_sum hn]
    push_cast
    rw [← mul_add, mul_div_assoc]
  -- 1. Integrality of row n k
  have hsum_even : 2 ∣ oddWeight n k + oddWeight n (other n k) := by
    rw [odd_sum, other_sum hn hk2, ← sum_add_distrib]
    apply dvd_sum
    intro u hu
    have hu_odd : ¬ 2 ∣ u := (mem_filter.mp (mem_filter.mp hu).1).2
    have hu'_odd : ¬ 2 ∣ oddPart n / u :=
      (mem_filter.mp (partner hn (mem_filter.mp hu).1)).2
    omega
  refine ⟨?_,by unfold row other;rw [hbr],by rw [hsym_eq,mul_div_cancel_left₀ _ hscale_ne],?_,?_⟩
  · obtain ⟨z,h⟩ := hsum_even
    refine ⟨z,?_⟩
    rw [row,← Nat.cast_add,h,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num)]
  · have one : 1∈oddDiv n := (mem_odd hn).mpr (one_dvd _)
    have t := single_le_sum (f:=fun d : ℕ => d) (fun d _ => Nat.zero_le d) one
    have p : (∑ d∈oddDiv n,(d:ℚ))≠0 := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show (∑ d∈oddDiv n,d)≠0 by omega)
    have e : (∑ d∈n.divisors,(d:ℚ))=(scale n:ℚ)*∑ d∈oddDiv n,(d:ℚ) := by
      rw [← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_mul]
      simpa using congrArg (Nat.cast : ℕ → ℚ) (aggregate hn (fun _ => 1))
    rw [hsym_eq,e,mul_assoc,mul_comm (row n k),← mul_assoc,
      mul_div_cancel_left₀ _ (mul_ne_zero hscale_ne p)]
  have h : allWeight n k+allWeight n (other n k)=2*∑ d∈B,(cells n d).card := by
    rw [block_sum hn,block_sum hn,← mul_add,odd_sum,other_sum hn hk2,
      ← sum_add_distrib,mul_sum,mul_sum]
    exact sum_congr rfl fun d hd => (area hn (mem_filter.mp hd).1).symm
  unfold symmetricPart
  rw [← Nat.cast_add,h,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num),Nat.cast_sum]
