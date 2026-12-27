import OMAReductions.R_oeis_a389523_R2

-- Source: https://oeis.org/A389523 (Zhi-Wei Sun, 16 November 2025)
-- Credit: @JeremyDevs for the statement
-- Credit: @para1lel for #288878, practical multiplication and the prefix argument
-- Credit: @JJYYY-JJY for the practical-number lemma in A209312
-- Credit: @kumagi for the counting arguments, adapting the convolution in #384430

/-!
# A389523, lower bound for the number of admissible shifts

The counting estimate is proved on three explicit regions. The first
uses a two-dimensional grid of multiples of a practical half d.
In particular the estimate holds when 9^k divides n and n ≤ 4 · 81^k.
The other two vary just one coordinate, giving long progressions even
when n has no useful square divisor. For d = 3^k, k ≥ 6, large_family
gives at least d³/3 distinct inputs coprime to 3 in [d⁴, 5d⁴] with
a count growing at least linearly in d.

For the remaining inputs the exact convolution from #384430 reduces
the question to two sparse sums over the residual r = d²m. An odd
d greater than one forces 9 ∣ r. When d is even its residue modulo
four is fixed by n modulo eight. The case d=2 has to be retained
separately, since then 2d is already practical without odd factors.

The converse establishes necessity of both remaining estimates.
The tuples counted by this step are auxiliary. They need the other
step of #288878 to imply the original representation statement.
-/

namespace OMA.R_oeis_a389523_R2_H1_R1
open OMA.S_oeis_a389523 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/oeis-a209312.R1.H2.R2.lean#L20-L134 (via LTS Wiki)
lemma covers_insert {s : Finset ℕ} {d : ℕ} (hs : (∀ k : ℕ, k ≤ ∑ a ∈ s, a → ∃ t : Finset ℕ, t ⊆ s ∧ ∑ a ∈ t, a = k)) (hds : d ∉ s)
    (hd : d ≤ (∑ a ∈ s, a) + 1) : (∀ k : ℕ, k ≤ ∑ a ∈ insert d s, a → ∃ t : Finset ℕ, t ⊆ insert d s ∧ ∑ a ∈ t, a = k) := by
  intro k hk
  rw [sum_insert hds] at hk
  by_cases h : k ≤ ∑ a ∈ s, a
  · obtain ⟨t, ht, heq⟩ := hs k h
    exact ⟨t, ht.trans (subset_insert _ _), heq⟩
  · obtain ⟨t, ht, heq⟩ := hs (k - d) (by omega)
    have hdt : d ∉ t := fun h ↦ hds (ht h)
    refine ⟨insert d t, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (ht ha)
    · rw [sum_insert hdt, heq]
      omega

lemma covers_of_prefix_bounds (s : Finset ℕ)
    (hs : ∀ d ∈ s, d ≤ (∑ a ∈ s.filter (· < d), a) + 1) : (∀ k : ℕ, k ≤ ∑ a ∈ s, a → ∃ t : Finset ℕ, t ⊆ s ∧ ∑ a ∈ t, a = k) := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro k hk
    have heq : k = 0 := by simpa using hk
    exact ⟨∅, empty_subset _, by simp [heq]⟩
  | insert d s hd ih =>
    have hds : d ∉ s := fun h ↦ (lt_irrefl d) (hd d h)
    refine covers_insert ?_ hds ?_
    · apply ih
      intro a ha
      have h := hs a (mem_insert_of_mem ha)
      rwa [filter_insert, if_neg (not_lt_of_ge (hd a ha).le)] at h
    · have h := hs d (mem_insert_self d s)
      rwa [filter_insert, if_neg (lt_irrefl d), filter_true_of_mem hd] at h

theorem prefix_criterion (a : ℕ) : Good a ↔ ∀ j ∈ (2*a).divisors,
    j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1 := by
  constructor
  · rintro (h|h) j hj
    · exact False.elim ((Nat.mem_divisors.mp hj).2 h)
    by_contra! hgap
    let k := (∑ t ∈ (2*a).divisors with t<j, t)+1
    have hk : k < j := hgap
    have hj' : j ≤ ∑ t ∈ (2*a).divisors, t := single_le_sum (fun t _ => Nat.zero_le t) hj
    obtain ⟨s,hs,he⟩ := h.2 k (hk.le.trans hj')
    have hsub : s ⊆ (2*a).divisors.filter (· < j) := by
      intro b hb
      have ht : b ≤ k := by
        rw [← he]
        exact single_le_sum (fun i _ => Nat.zero_le i) hb
      exact mem_filter.mpr ⟨hs hb,ht.trans_lt hk⟩
    have hle := sum_le_sum_of_subset (f:=fun t : ℕ => t) hsub
    rw [he] at hle
    unfold k at hle
    omega
  intro h
  by_cases he : 2*a=0
  · exact .inl he
  exact .inr ⟨by omega,covers_of_prefix_bounds _ h⟩

lemma pair_iff (t x z : ℕ) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    (Good x ∧ Good z ∧ 2*x^2+z^2=t) ↔ x ∈ X t ∧ z=(t-2*x^2).sqrt := by
  intro G X
  constructor
  · rintro ⟨hx,hz,he⟩
    have hs : z=(t-2*x^2).sqrt := by rw [← he,Nat.add_sub_cancel_left,sq z,Nat.sqrt_eq]
    have hl : x ≤ (t/2).sqrt := by rw [Nat.le_sqrt,← sq];omega
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,hs⟩
    dsimp only
    rw [← hs]
    exact ⟨(prefix_criterion _).mp hx,(prefix_criterion _).mp hz,he⟩
  rintro ⟨h,rfl⟩
  obtain ⟨hx,hz,he⟩ := (mem_filter.mp h).2
  exact ⟨(prefix_criterion _).mpr hx,(prefix_criterion _).mpr hz,he⟩

lemma scale_iff (r d m : ℕ) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    (Good d ∧ 0 < d ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ r=d^2*m) ↔
    d ∈ D r ∧ m=r/d^2 := by
  intro G D
  constructor
  · rintro ⟨hg,hd,hm,hl,hc,rfl⟩
    have ht : 0 < d^2*m := by positivity
    have hx := Nat.mul_div_cancel_left m (pow_pos hd 2)
    refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _,ht.ne'⟩,?_⟩,hx.symm⟩
    dsimp only
    rw [hx]
    exact ⟨(prefix_criterion _).mp hg,dvd_mul_right _ _,hm,hl,hc⟩
  rintro ⟨h,rfl⟩
  obtain ⟨hd,hg,he,hm,hl,hc⟩ := mem_filter.mp h
  exact ⟨(prefix_criterion _).mpr hg,Nat.pos_of_mem_divisors hd,hm,hl,hc,(Nat.mul_div_cancel' he).symm⟩

lemma in_fiber (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
    (r : ℕ) (hr : r ≤ n) (x z d m : ℕ) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    ((x,z,d,m) ∈ S ∧ d^2*m=r) ↔
      (x,d) ∈ X (n-r) ×ˢ D r ∧ z=(n-r-2*x^2).sqrt ∧ m=r/d^2 := by
  intro G X D
  have hP : (Good x ∧ Good z ∧ 2*x^2+z^2=n-r) ↔
      x ∈ X (n-r) ∧ z=(n-r-2*x^2).sqrt := pair_iff _ _ _
  have hD : (Good d ∧ 0 < d ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ r=d^2*m) ↔
      d ∈ D r ∧ m=r/d^2 := scale_iff _ _ _
  rw [hS,mem_product]
  constructor
  · rintro ⟨⟨hx,hz,hd,h₁,h₂,h₃,h₄,h₅⟩,he⟩
    obtain ⟨hX,hz'⟩ := hP.mp ⟨hx,hz,by omega⟩
    obtain ⟨hY,hm'⟩ := hD.mp ⟨hd,h₁,h₂,h₃,h₄,he.symm⟩
    exact ⟨⟨hX,hY⟩,hz',hm'⟩
  rintro ⟨⟨hX,hY⟩,hz',hm'⟩
  obtain ⟨hx,hz,ht⟩ := hP.mpr ⟨hX,hz'⟩
  obtain ⟨hd,h₁,h₂,h₃,h₄,he⟩ := hD.mpr ⟨hY,hm'⟩
  exact ⟨⟨hx,hz,hd,h₁,h₂,h₃,h₄,by omega⟩,he.symm⟩

/-- Every weight in the quotient variable gives a one-dimensional convolution. -/
theorem convolution (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
    (f : ℕ → ℤ) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    (∑ t ∈ S, f t.2.2.2) =
      ∑ r ∈ Icc 1 n, ((X (n-r)).card:ℤ) * ∑ d ∈ D r, f (r/d^2) := by
  intro G X D
  let R := fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1^2*t.2.2.2
  have hr : ∀ t ∈ S, R t ∈ Icc 1 n := by
    rintro ⟨x,z,d,m⟩ ht
    obtain ⟨_,_,_,hd,hm,_,_,he⟩ := (hS x z d m).mp ht
    have hp : 0 < d^2*m := by positivity
    exact mem_Icc.mpr ⟨hp,by dsimp only [R];omega⟩
  rw [← sum_fiberwise_of_maps_to hr]
  apply sum_congr rfl
  intro r h
  have hf (x z d m : ℕ) : (x,z,d,m) ∈ S.filter (fun t => R t=r) ↔
      (x,d) ∈ X (n-r) ×ˢ D r ∧ z=(n-r-2*x^2).sqrt ∧ m=r/d^2 := by
    rw [mem_filter]
    exact in_fiber n S hS r (mem_Icc.mp h).2 x z d m
  calc
    _ = ∑ u ∈ X (n-r) ×ˢ D r, f (r/u.2^2) := by
      apply sum_bij (fun t _ => (t.1,t.2.2.1))
      · rintro ⟨x,z,d,m⟩ ht
        exact ((hf x z d m).mp ht).1
      · rintro ⟨x,z,d,m⟩ ht ⟨y,w,b,k⟩ hs e
        change (x,d)=(y,b) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        obtain ⟨_,rfl,rfl⟩ := (hf x z d m).mp ht
        obtain ⟨_,rfl,rfl⟩ := (hf x w d k).mp hs
        rfl
      · rintro ⟨x,d⟩ hx
        exact ⟨(x,(n-r-2*x^2).sqrt,d,r/d^2),(hf _ _ _ _).mpr ⟨hx,rfl,rfl⟩,rfl⟩
      rintro ⟨x,z,d,m⟩ ht
      exact congrArg f ((hf x z d m).mp ht).2.2
    _ = _ := by simp only [sum_product,sum_const,nsmul_eq_mul]

/-- The specification in H1 always defines a finite set. -/
theorem exists_table (n : ℕ) :
    ∃ S : Finset (ℕ × ℕ × ℕ × ℕ), ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m := by
  classical
  let U := range (n+1)
  let P := fun (x z d m : ℕ) => Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m
  refine ⟨(U ×ˢ U ×ˢ U ×ˢ U).filter (fun t => P t.1 t.2.1 t.2.2.1 t.2.2.2),?_⟩
  intro x z d m
  change _ ↔ P x z d m
  simp only [mem_filter,mem_product,U,mem_range,and_iff_right_iff_imp]
  rintro ⟨_,_,_,hd,hm,_,_,hn⟩
  have lt (a : ℕ) : a ≤ a^2 := by nlinarith
  have hl : d^2 ≤ d^2*m := Nat.le_mul_of_pos_right _ (by omega)
  have hr : m ≤ d^2*m := Nat.le_mul_of_pos_left _ (by positivity)
  have := lt x
  have := lt z
  have := lt d
  omega

theorem table_size (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    S.card = ∑ r ∈ Icc 1 n, (X (n-r)).card * (D r).card := by
  intro G X D
  have he := convolution n S hS (fun _ => 1)
  dsimp only at he
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  exact_mod_cast he

lemma coef_le {a b : ℕ} (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! he
  exact (Nat.pow_lt_pow_left he (by decide : 2≠0)).not_ge h

lemma mod_shift (j e : ℕ) (he : e < 2) :
    (4*j+2*e)^2 % 8 = 4*e := by
  have h : e^2=e := by interval_cases e <;> rfl
  rw [show (4*j+2*e)^2 = 4*e+8*(2*j^2+2*j*e) by nlinarith]
  omega

lemma two_square (i : ℕ) : 2*(2*i)^2%8 = 0 := by
  rw [show 2*(2*i)^2=8*i^2 by ring,Nat.mul_mod_right]

/-- Lower bound from one practical scale and an odd quotient.
No primality or factorization hypothesis on t is required. -/
theorem square_grid (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) (d t k : ℕ)
    (hd : 0 < d) (hg : Good d) (he : n=d^2*t) (ht : Odd t)
    (hl : 2*(2*k)^2+(4*k+2)^2+2 ≤ t) (hu : t ≤ (2*d+1)^2) :
    (k+1)^2 ≤ S.card := by
  let e := t%8/4
  have he' : e < 2 := by unfold e;omega
  let R := range (k+1) ×ˢ range (k+1)
  let f := fun x : ℕ × ℕ =>
    (d*(2*x.1),d*(4*x.2+2*e),d,t-(2*(2*x.1)^2+(4*x.2+2*e)^2))
  have hin : Set.MapsTo f ↑R ↑S := by
    rintro ⟨i,j⟩ hx
    simp only [mem_coe,R,mem_product,mem_range] at hx
    have hi := Nat.pow_le_pow_left (show 2*i ≤ 2*k by omega) 2
    have hj := Nat.pow_le_pow_left (show 4*j+2*e ≤ 4*k+2 by omega) 2
    have hx' : 2*i ≤ 2*d+1 := coef_le (by omega)
    have hz' : 4*j+2*e ≤ 2*d+1 := coef_le (by omega)
    let u := 2*(2*i)^2+(4*j+2*e)^2
    have hu' : u+2 ≤ t := by unfold u;omega
    have hc : (t-u)%8=1 ∨ (t-u)%8=3 := by
      have h₁ := mod_shift j e he'
      have h₂ := two_square i
      rw [Nat.odd_iff] at ht
      unfold u
      unfold e at *
      omega
    apply (hS _ _ _ _).mpr
    refine ⟨OMA.R_oeis_a389523_R2.scale hg hx',OMA.R_oeis_a389523_R2.scale hg hz',
      hg,hd,show 1<t-u by omega,(Nat.sub_le _ _).trans hu,hc,?_⟩
    have hq : d^2*(t-u)+d^2*u=d^2*t := by rw [← mul_add,Nat.sub_add_cancel (by omega)]
    rw [he,← hq]
    unfold u
    ring
  have inj : Set.InjOn f ↑R := by
    rintro ⟨i,j⟩ _ ⟨a,b⟩ _ h
    simp only [f,Prod.mk.injEq] at h ⊢
    have hi := Nat.mul_left_cancel hd h.1
    have hj := Nat.mul_left_cancel hd h.2.1
    omega
  simpa only [R,card_product,card_range,sq] using card_le_card_of_injOn f hin inj

lemma log_growth (j : ℕ) (hj : 24 ≤ j) : 26244*j^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith

lemma grid_threshold (n : ℕ) (hn : 16777216 ≤ n) :
    let k := n.log2.sqrt
    2*(2*k)^2+(4*k+2)^2+2 ≤ 36*n.log2 ∧ 26244*n.log2^2 ≤ n := by
  intro k
  have hj : 24 ≤ n.log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) hn
  have hk : 4 ≤ k := Nat.le_sqrt.mpr (by omega)
  have hs : k*k ≤ n.log2 := Nat.sqrt_le _
  exact ⟨by nlinarith, (log_growth _ hj).trans (Nat.log2_self_le (by omega))⟩

theorem square_window (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) (hn : 16777216 ≤ n) (ho : Odd n)
    (d : ℕ) (hd : 0 < d) (hg : Good d) (hv : d^2 ∣ n)
    (hl : 36*n.log2*d^2 ≤ n) (hu : n ≤ (2*d+1)^2*d^2) :
    n.log2 < S.card := by
  obtain ⟨t,he⟩ := hv
  have ht : Odd t := Nat.Odd.of_mul_right (he ▸ ho : Odd (d^2*t))
  have hp : 0 < d^2 := pow_pos hd _
  have hh : 36*n.log2 ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← he,mul_comm]
    exact hl
  have hh' : t ≤ (2*d+1)^2 := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← he,mul_comm _ ((2*d+1)^2)]
    exact hu
  have hs := square_grid n S hS d t n.log2.sqrt hd hg he ht
    ((grid_threshold n hn).1.trans hh) hh'
  apply lt_of_lt_of_le _ hs
  rw [sq]
  exact Nat.lt_succ_sqrt _

/-- A window of fixed multiplicative width always suffices at the scale
of the fourth root. -/
theorem fourth_root (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) (hn : 16777216 ≤ n) (ho : Odd n)
    (d : ℕ) (hd : 0 < d) (hg : Good d) (hv : d^2 ∣ n)
    (hl : n ≤ 4*d^4) (hu : 4*d^4 ≤ 81*n) :
    n.log2 < S.card := by
  apply square_window n S hS hn ho d hd hg hv
  · apply coef_le
    have h := Nat.mul_le_mul (grid_threshold n hn).2 hu
    nlinarith
  exact hl.trans (by nlinarith)

/-- Starting with a good scale below the window, lift it in steps
of three until it first enters the window. -/
theorem lift_three (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) (hn : 16777216 ≤ n) (ho : Odd n)
    (a k : ℕ) (ha : 0 < a) (hg : Good a) (hv : (a*3^k)^2 ∣ n)
    (hl : 4*a^4 ≤ 81*n) (hu : n ≤ 4*(a*3^k)^4) :
    n.log2 < S.card := by
  have good (i : ℕ) : Good (a*3^i) := by
    induction i with
    | zero => simpa using hg
    | succ i ih =>
      rw [pow_succ,← mul_assoc]
      have hp : 0 < a*3^i := by positivity
      exact OMA.R_oeis_a389523_R2.scale ih (by omega)
  have hex : ∃ i : ℕ, n ≤ 4*(a*3^i)^4 := ⟨k,hu⟩
  let j := Nat.find hex
  have hj : j ≤ k := Nat.find_min' hex hu
  have low : n ≤ 4*(a*3^j)^4 := Nat.find_spec hex
  have hh : (a*3^j)^2 ∣ n :=
    (pow_dvd_pow_of_dvd (mul_dvd_mul_left a (Nat.pow_dvd_pow 3 hj)) 2).trans hv
  apply fourth_root n S hS hn ho (a*3^j) (by positivity) (good j) hh low
  by_cases he : j=0
  · simpa [he] using hl
  have ht : ¬ n ≤ 4*(a*3^(j-1))^4 := Nat.find_min hex (show j-1 < j by omega)
  have heq : a*3^j = a*3^(j-1)*3 := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [heq,mul_pow]
  omega

theorem three_power (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) (hn : 16777216 ≤ n) (ho : Odd n)
    (k : ℕ) (hv : 9^k ∣ n) (hu : n ≤ 4*81^k) :
    n.log2 < S.card := by
  have h : Good 1 := (prefix_criterion _).mpr (by decide +kernel)
  apply lift_three n S hS hn ho 1 k (by decide) h _ (by omega)
  · rw [one_mul,← pow_mul,mul_comm k, pow_mul]
    exact hu
  rw [one_mul,← pow_mul,mul_comm k,pow_mul]
  exact hv

/-- Hold x fixed and vary z in a progression of step 4d. -/
theorem vary_z (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
    (x d t k : ℕ) (hx : Good x) (hd : 0 < d) (hg : Good d)
    (he : n=2*x^2+d^2*t) (ht : Odd t)
    (hl : (4*k+2)^2+2 ≤ t) (hu : t ≤ (2*d+1)^2) : k < S.card := by
  let e := t%8/4
  have he' : e<2 := by unfold e;omega
  let f := fun j : ℕ => (x,d*(4*j+2*e),d,t-(4*j+2*e)^2)
  have hin : Set.MapsTo f ↑(range (k+1)) ↑S := by
    intro j hj
    have h := mem_range.mp hj
    have hj' := Nat.pow_le_pow_left (show 4*j+2*e ≤ 4*k+2 by omega) 2
    have hz : 4*j+2*e ≤ 2*d+1 := coef_le (by omega)
    have hc : (t-(4*j+2*e)^2)%8=1 ∨ (t-(4*j+2*e)^2)%8=3 := by
      have hm := mod_shift j e he'
      rw [Nat.odd_iff] at ht
      unfold e at *
      omega
    apply (hS _ _ _ _).mpr
    refine ⟨hx,OMA.R_oeis_a389523_R2.scale hg hz,hg,hd,by omega,(Nat.sub_le _ _).trans hu,hc,?_⟩
    have hh : d^2*t=d^2*(4*j+2*e)^2 + d^2*(t-(4*j+2*e)^2) := by
      rw [← mul_add,Nat.add_sub_of_le (by omega)]
    rw [he,hh]
    ring
  have inj : Set.InjOn f ↑(range (k+1)) := by
    intro i _ j _ h
    have e' : d*(4*i+2*e)=d*(4*j+2*e) := congrArg (fun a => a.2.1) h
    have := Nat.mul_left_cancel hd e'
    omega
  simpa using card_le_card_of_injOn f hin inj

/-- Hold z fixed and vary x in a progression of step 2d. -/
theorem vary_x (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
    (z d t k : ℕ) (hz : Good z) (hd : 0 < d) (hg : Good d)
    (he : n=z^2+d^2*t) (ht : t%8=1 ∨ t%8=3 ∨ t%8=5)
    (hl : 2*(2*k+1)^2+2 ≤ t) (hu : t ≤ (2*d+1)^2) : k < S.card := by
  let e := t%8/4
  have he' : e<2 := by unfold e;omega
  let f := fun j : ℕ => (d*(2*j+e),z,d,t-2*(2*j+e)^2)
  have hin : Set.MapsTo f ↑(range (k+1)) ↑S := by
    intro j hj
    have h := mem_range.mp hj
    have hj' := Nat.pow_le_pow_left (show 2*j+e ≤ 2*k+1 by omega) 2
    have hx : 2*j+e ≤ 2*d+1 := coef_le (by omega)
    have hc : (t-2*(2*j+e)^2)%8=1 ∨ (t-2*(2*j+e)^2)%8=3 := by
      have hsq : e^2=e := by interval_cases e <;> rfl
      have hm : 2*(2*j+e)^2=2*e+8*(j^2+j*e) := by nlinarith
      unfold e at *
      omega
    apply (hS _ _ _ _).mpr
    refine ⟨OMA.R_oeis_a389523_R2.scale hg hx,hz,hg,hd,by omega,(Nat.sub_le _ _).trans hu,hc,?_⟩
    have hh : d^2*t=d^2*(2*(2*j+e)^2) + d^2*(t-2*(2*j+e)^2) := by
      rw [← mul_add,Nat.add_sub_of_le (by omega)]
    rw [he,hh]
    ring
  have inj : Set.InjOn f ↑(range (k+1)) := by
    intro i _ j _ h
    have e' : d*(2*i+e)=d*(2*j+e) := congrArg Prod.fst h
    have := Nat.mul_left_cancel hd e'
    omega
  simpa using card_le_card_of_injOn f hin inj

/-- A larger quantitative bound in the central part of the window. -/
theorem dense_grid (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) (d t : ℕ) (hd : 12 ≤ d) (hg : Good d)
    (he : n=d^2*t) (ht : Odd t) (hl : d^2 ≤ t) (hu : t ≤ (2*d+1)^2) :
    d^2 < 36*S.card ∧ n.sqrt < 108*S.card := by
  let k := d/6
  have hk : 2 ≤ k := by unfold k;omega
  have h₁ : 6*k ≤ d := by unfold k;omega
  have h₂ : d < 6*(k+1) := by unfold k;omega
  have hlo : 2*(2*k)^2+(4*k+2)^2+2 ≤ t := by
    nlinarith [Nat.pow_le_pow_left h₁ 2]
  have h := square_grid n S hS d t k (by omega) hg he ht hlo hu
  have hh : d^2 < 36*S.card := by
    nlinarith [Nat.pow_lt_pow_left h₂ (by decide : 2≠0)]
  have hs : n.sqrt ≤ 3*d^2 := by
    apply coef_le
    rw [sq n.sqrt]
    apply (Nat.sqrt_le n).trans
    rw [he]
    have h₃ : t ≤ (3*d)^2 := hu.trans (Nat.pow_le_pow_left (by omega) _)
    nlinarith [Nat.mul_le_mul_left (d^2) h₃]
  exact ⟨hh,by omega⟩

lemma large_scale (j : ℕ) (hj : 8 ≤ j) : 16*j+32 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ 2 j];omega

/-- For every sufficiently large good odd d this gives a family even
when n is coprime to d, for example x=1. -/
theorem translated_band (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) (x d t : ℕ) (hd : 256 ≤ d)
    (hx : Good x) (hg : Good d) (he : n=2*x^2+d^2*t) (ht : Odd t)
    (h₀ : x ≤ d^2) (hl : d^2 ≤ t) (hu : t ≤ (2*d+1)^2) :
    n.log2 < S.card ∧ (d-3)/4 < S.card := by
  have hd' : 0 < d := by omega
  have h₁ : n ≤ 11*d^4 := by
    have h₃ : t ≤ (3*d)^2 := hu.trans (Nat.pow_le_pow_left (by omega) _)
    nlinarith [Nat.pow_le_pow_left h₀ 2,Nat.mul_le_mul_left (d^2) h₃]
  have h₂ : d < 2^(d.log2+1) := (Nat.log2_lt hd'.ne').mp (by omega)
  have h₃ : n.log2 < 4+4*(d.log2+1) := by
    have ht' : 0 < t := (pow_pos hd' 2).trans_le hl
    have hn : n≠0 := by rw [he];positivity
    rw [Nat.log2_lt hn,pow_add,mul_comm 4, pow_mul]
    nlinarith [Nat.pow_lt_pow_left h₂ (by decide : 4≠0)]
  have h₄ : 8 ≤ d.log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) hd
  have h₅ := (large_scale _ h₄).trans (Nat.log2_self_le hd'.ne')
  have apply_shift (k : ℕ) (hk : 4*k+3 ≤ d) : k < S.card := by
    apply vary_z n S hS x d t k hx hd' hg he ht _ hu

    nlinarith [Nat.pow_le_pow_left hk 2]
  exact ⟨apply_shift _ (by omega),apply_shift _ (by omega)⟩

/-- Every odd admissible coordinate except one must be a multiple of three. -/
theorem odd_good (x : ℕ) (h : Good x) (ho : Odd x) : x=1 ∨ 3 ∣ x := by
  by_contra! hh
  have hx : 0 < x := by rcases ho with ⟨a,ha⟩;omega
  have hg : Practical (2*x) := h.resolve_left (by omega)
  have hx' : 4 ≤ 2*x := by omega
  have he : 2*x ≤ ∑ t ∈ (2*x).divisors, t := single_le_sum (fun t _ => Nat.zero_le t)
    (Nat.mem_divisors_self _ (by omega))
  obtain ⟨s,hs,hsum⟩ := hg.2 4 (hx'.trans he)
  have sub : s ⊆ ({1,2}:Finset ℕ) := by
    intro i hi
    have hle : i ≤ 4 := by rw [← hsum];exact single_le_sum (fun j _ => Nat.zero_le j) hi
    have hd := Nat.dvd_of_mem_divisors (hs hi)
    have hi' := Nat.pos_of_mem_divisors (hs hi)
    rw [Nat.odd_iff] at ho
    simp only [mem_insert,mem_singleton]
    interval_cases i <;> omega
  have := sum_le_sum_of_subset (f:=fun i : ℕ => i) sub
  norm_num [hsum] at this

lemma parity_support (n r x d : ℕ) (hr : r ≤ n) (ho : Odd n) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    x ∈ X (n-r) → d ∈ D r →
    (r%8=1 ∨ r%8=3 ∨ (n%8=1 ∨ n%8=3) ∧ r%8=0 ∧ d%4=0 ∨
      (n%8=5 ∨ n%8=7) ∧ r%8=4 ∧ d%4=2) := by
  intro G X D hx hd
  obtain ⟨_,_,ht⟩ := (pair_iff (n-r) x (n-r-2*x^2).sqrt).mpr ⟨hx,rfl⟩
  obtain ⟨_,_,_,_,hc,he⟩ := (scale_iff r d (r/d^2)).mpr ⟨hd,rfl⟩
  have hr' : r%8=1 ∨ r%8=3 ∨ r%8=0 ∧ d%4=0 ∨ r%8=4 ∧ d%4=2 := by
    have e : r%8=((d%8)^2%8*((r/d^2)%8))%8 := by
      conv_lhs => rw [he,Nat.mul_mod,Nat.pow_mod]
    have hh := Nat.mod_lt d (by decide : 0<8)
    interval_cases hd' : d%8 <;> rcases hc with h|h <;> rw [h] at e <;> norm_num at e <;> omega
  have sqres (a : ℕ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt a (by decide : 0<8)
    interval_cases h : a%8 <;> decide
  have h₁ := sqres x
  have h₂ := sqres (n-r-2*x^2).sqrt
  rw [Nat.odd_iff] at ho
  omega

/-- If 2d contains exactly two factors of two, the sum of its
power-of-two divisors is 7. Representing 8 forces a small odd prime. -/
lemma next_prime (d : ℕ) (hg : Good d) (hd : 6 ≤ d) (he : d%4=2) :
    3 ∣ d ∨ 5 ∣ d ∨ 7 ∣ d := by
  by_contra! h
  have hp : Practical (2*d) := hg.resolve_left (by omega)
  have hle : 2*d ≤ ∑ t ∈ (2*d).divisors, t := single_le_sum (fun i _ => Nat.zero_le i)
    (Nat.mem_divisors_self _ (by omega))
  obtain ⟨s,hs,hsum⟩ := hp.2 8 (by omega)
  have sub : s ⊆ ({1,2,4}:Finset ℕ) := by
    intro i hi
    have hi₁ : i ≤ 8 := by rw [← hsum];exact single_le_sum (fun j _ => Nat.zero_le j) hi
    have hi₂ := Nat.pos_of_mem_divisors (hs hi)
    have hi₃ := Nat.dvd_of_mem_divisors (hs hi)
    simp only [mem_insert,mem_singleton]
    interval_cases i <;> omega
  have := sum_le_sum_of_subset (f:=fun i : ℕ => i) sub
  norm_num [hsum] at this

lemma thin_support (n r x d : ℕ) (hr : r ≤ n) (ho : Odd n) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let E := fun r : ℕ => r=3 ∨ 9 ∣ r ∨
      (n%8=1 ∨ n%8=3) ∧ 16 ∣ r ∨
      (n%8=5 ∨ n%8=7) ∧ (r=12 ∨ r=44 ∨ r=68 ∨ r=76 ∨ r%8=4 ∧ (25 ∣ r ∨ 49 ∣ r))
    x ∈ X (n-r) → d ∈ D r → E r := by
  intro G X D E hx hd
  have hp := parity_support n r x d hr ho hx hd
  obtain ⟨hg,hd',hm,hb,hc,he⟩ := (scale_iff r d (r/d^2)).mpr ⟨hd,rfl⟩
  have hv : d^2 ∣ r := (mem_filter.mp hd).2.2.1
  have lift (a : ℕ) (ha : a ∣ d) : a^2 ∣ r := (pow_dvd_pow_of_dvd ha 2).trans hv
  have odd (h : r%8=1 ∨ r%8=3) : r=3 ∨ 9 ∣ r := by
    have hh : Odd d := by
      rw [Nat.odd_iff]
      by_contra! hf
      have hh := lift 2 (by omega)
      omega
    rcases odd_good d hg hh with h₁|h₃
    · rw [h₁] at he hm hb hc
      norm_num at he hm hb hc
      omega
    exact .inr (lift 3 h₃)
  unfold E
  rcases hp with h|h|h|h
  · exact (odd (.inl h)).imp_right Or.inl
  · exact (odd (.inr h)).imp_right Or.inl
  · exact .inr (.inr (.inl ⟨h.1,lift 4 (by omega)⟩))
  by_cases h₁ : d=2
  · rw [h₁] at he hm hb hc
    norm_num at he hm hb hc
    have he' : r/4=3 ∨ r/4=9 ∨ r/4=11 ∨ r/4=17 ∨ r/4=19 ∨ r/4=25 := by omega
    rcases he' with h'|h'|h'|h'|h'|h' <;> omega
  rcases next_prime d hg (by omega) h.2.2 with h₃|h₅|h₇
  · exact .inr (.inl (lift 3 h₃))
  · have h₅' : 25 ∣ r := lift 5 h₅
    omega
  have h₇' : 49 ∣ r := lift 7 h₇
  omega

theorem thin_count (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m) (ho : Odd n) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let E := fun r : ℕ => r=3 ∨ 9 ∣ r ∨
      (n%8=1 ∨ n%8=3) ∧ 16 ∣ r ∨
      (n%8=5 ∨ n%8=7) ∧ (r=12 ∨ r=44 ∨ r=68 ∨ r=76 ∨ r%8=4 ∧ (25 ∣ r ∨ 49 ∣ r))
    S.card = ∑ r ∈ Icc 1 n with E r, (X (n-r)).card * (D r).card := by
  intro G X D E
  have he : S.card = ∑ r ∈ Icc 1 n, (X (n-r)).card * (D r).card := table_size n S hS
  rw [he]
  symm
  apply sum_subset (filter_subset _ _)
  intro r hr h
  have he' : ¬E r := fun hh => h (mem_filter.mpr ⟨hr,hh⟩)
  by_cases hx : (X (n-r)).Nonempty
  · obtain ⟨x,hx⟩ := hx
    have hd : ¬(D r).Nonempty := by
      rintro ⟨d,hd⟩
      exact he' (thin_support n r x d (mem_Icc.mp hr).2 ho hx hd)
    simp [not_nonempty_iff_eq_empty.mp hd]
  simp [not_nonempty_iff_eq_empty.mp hx]

lemma count1 (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
    (hn : n%8=1 ∨ n%8=3) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let E := fun r : ℕ => r=3 ∨ 9 ∣ r ∨ 16 ∣ r
    S.card = ∑ r ∈ Icc 1 n with E r, (X (n-r)).card * (D r).card := by
  have he := thin_count n S hS (Nat.odd_iff.mpr (by omega))
  have hx : ¬ (n%8=5 ∨ n%8=7) := by omega
  dsimp only at he ⊢
  simpa only [hn,hx,true_and,false_and,or_false] using he

lemma count2 (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : ∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
    (hn : n%8=5 ∨ n%8=7) :
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let E := fun r : ℕ => r=3 ∨ 9 ∣ r ∨ r=12 ∨ r=44 ∨ r=68 ∨ r=76 ∨ r%8=4 ∧ (25 ∣ r ∨ 49 ∣ r)
    S.card = ∑ r ∈ Icc 1 n with E r, (X (n-r)).card * (D r).card := by
  have he := thin_count n S hS (Nat.odd_iff.mpr (by omega))
  have hx : ¬ (n%8=1 ∨ n%8=3) := by omega
  dsimp only at he ⊢
  simpa only [hn,hx,true_and,false_and,false_or] using he

def H1 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → (n%8=1 ∨ n%8=3) →
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let E := fun r : ℕ => r=3 ∨ 9 ∣ r ∨ 16 ∣ r
    (∀ d : ℕ, 0 < d → G d → d^2 ∣ n → n ≤ (2*d+1)^2*d^2 → n < 36*n.log2*d^2) →
    (∀ d x t : ℕ, 0 < d → G d → G x → n=2*x^2+d^2*t → Odd t →
      t ≤ (2*d+1)^2 → t < (4*n.log2+2)^2+2) →
    (∀ d z t : ℕ, 0 < d → G d → G z → n=z^2+d^2*t → (t%8=1 ∨ t%8=3 ∨ t%8=5) →
      t ≤ (2*d+1)^2 → t < 2*(2*n.log2+1)^2+2) →
    n.log2 < ∑ r ∈ Icc 1 n with E r, (X (n-r)).card * (D r).card

def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → (n%8=5 ∨ n%8=7) →
    let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
      j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
    let X := fun t : ℕ => (range ((t/2).sqrt+1)).filter fun x =>
      let z := (t-2*x^2).sqrt
      G x ∧ G z ∧ 2*x^2+z^2=t
    let D := fun r : ℕ => r.divisors.filter fun d =>
      let m := r/d^2
      G d ∧ d^2 ∣ r ∧ 1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3)
    let E := fun r : ℕ => r=3 ∨ 9 ∣ r ∨ r=12 ∨ r=44 ∨ r=68 ∨ r=76 ∨ r%8=4 ∧ (25 ∣ r ∨ 49 ∣ r)
    (∀ d : ℕ, 0 < d → G d → d^2 ∣ n → n ≤ (2*d+1)^2*d^2 → n < 36*n.log2*d^2) →
    (∀ d x t : ℕ, 0 < d → G d → G x → n=2*x^2+d^2*t → Odd t →
      t ≤ (2*d+1)^2 → t < (4*n.log2+2)^2+2) →
    (∀ d z t : ℕ, 0 < d → G d → G z → n=z^2+d^2*t → (t%8=1 ∨ t%8=3 ∨ t%8=5) →
      t ≤ (2*d+1)^2 → t < 2*(2*n.log2+1)^2+2) →
    n.log2 < ∑ r ∈ Icc 1 n with E r, (X (n-r)).card * (D r).card

theorem main : H1 → H2 → OMA.R_oeis_a389523_R2.H1 := by
  intro h₁ h₂ n hn ho
  obtain ⟨S,hS⟩ := exists_table n
  refine ⟨S,hS,?_⟩
  by_contra! hs
  let G := fun a : ℕ => ∀ j ∈ (2*a).divisors,
    j ≤ (∑ k ∈ (2*a).divisors with k<j, k)+1
  have window : ∀ d : ℕ, 0 < d → G d → d^2 ∣ n → n ≤ (2*d+1)^2*d^2 →
      n < 36*n.log2*d^2 := by
    intro d hd hg hv hu
    by_contra! hl
    exact (square_window n S hS hn ho d hd ((prefix_criterion _).mpr hg) hv hl hu).not_ge hs
  have zshift : ∀ d x t : ℕ, 0 < d → G d → G x → n=2*x^2+d^2*t → Odd t →
      t ≤ (2*d+1)^2 → t < (4*n.log2+2)^2+2 := by
    intro d x t hd hg hx he ht hu
    by_contra! hl
    exact (vary_z n S hS x d t n.log2 ((prefix_criterion _).mpr hx) hd
      ((prefix_criterion _).mpr hg) he ht hl hu).not_ge hs
  have xshift : ∀ d z t : ℕ, 0 < d → G d → G z → n=z^2+d^2*t → (t%8=1 ∨ t%8=3 ∨ t%8=5) →
      t ≤ (2*d+1)^2 → t < 2*(2*n.log2+1)^2+2 := by
    intro d z t hd hg hz he ht hu
    by_contra! hl
    exact (vary_x n S hS z d t n.log2 ((prefix_criterion _).mpr hz) hd
      ((prefix_criterion _).mpr hg) he ht hl hu).not_ge hs
  rw [Nat.odd_iff] at ho
  by_cases h : n%8=1 ∨ n%8=3
  · rw [count1 n S hS h] at hs
    exact (h₁ n hn h window zshift xshift).not_ge hs
  have h' : n%8=5 ∨ n%8=7 := by omega
  rw [count2 n S hS h'] at hs
  exact (h₂ n hn h' window zshift xshift).not_ge hs

theorem converse (h : OMA.R_oeis_a389523_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro n hn ho
    obtain ⟨S,hS,hs⟩ := h n hn (Nat.odd_iff.mpr (by omega))
    rw [count1 n S hS ho] at hs
    exact fun _ _ _ => hs
  intro n hn ho
  obtain ⟨S,hS,hs⟩ := h n hn (Nat.odd_iff.mpr (by omega))
  rw [count2 n S hS ho] at hs
  exact fun _ _ _ => hs

lemma scale_powers (k : ℕ) : Good (2^k) ∧ Good (3^k) := by
  induction k with
  | zero =>
    have h : Good 1 := (prefix_criterion _).mpr (by decide +kernel)
    exact ⟨h,h⟩
  | succ k ih =>
    rw [pow_succ' 2,pow_succ 3]
    have hp : 0 < 3^k := by positivity
    exact ⟨OMA.R_oeis_a389523_R2.double_coord ih.1,
      OMA.R_oeis_a389523_R2.scale ih.2 (by omega)⟩

lemma unique_square {k a u v : ℕ} (hc : Nat.Coprime 3 a)
    (hu : u%3=1) (hv : v%3=1) (hu' : u < (3^k)^2) (hv' : v < (3^k)^2)
    (he : 2*(a*u)^2 ≡ 2*(a*v)^2 [MOD (3^k)^2]) : u=v := by
  have step (x y : ℕ) (hx : x%3=1) (hy : y%3=1) (hy' : y < (3^k)^2)
      (hl : x ≤ y) (hm : 2*(a*x)^2 ≡ 2*(a*y)^2 [MOD (3^k)^2]) : x=y := by
    have hxy : Nat.Coprime 3 (x+y) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have hcp : Nat.Coprime 3 (2*a^2*(x+y)) :=
      ((show Nat.Coprime 3 2 by decide).mul_right (hc.pow_right 2)).mul_right hxy
    have hh : 2*(a*y)^2 = 2*(a*x)^2 + 2*a^2*(x+y)*(y-x) := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [Nat.add_sub_cancel_left]
      ring
    rw [hh] at hm
    have hd := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp hm
    rw [Nat.add_sub_cancel_left] at hd
    have hd' := ((hcp.pow_left k).pow_left 2).dvd_of_dvd_mul_left hd
    by_contra! hne
    have := Nat.le_of_dvd (by omega : 0 < y-x) hd'
    omega
  rcases le_total u v with h|h
  · exact step _ _ hu hv hv' h he
  exact (step _ _ hv hu hu' h he.symm).symm

lemma distinct_inputs (k a : ℕ) (hc : Nat.Coprime 3 a) :
    let d := 3^k
    let F := fun p : ℕ × ℕ => 2*(a*(3*p.1+1))^2+d^2*(d^2+2*p.2)
    Set.InjOn F ↑(range (d/3) ×ˢ range (d^2)) := by
  intro d F
  rintro ⟨i,j⟩ hi ⟨u,v⟩ hu he
  simp only [mem_coe,mem_product,mem_range] at hi hu
  dsimp only [F] at he
  have hm : 2*(a*(3*i+1))^2 ≡ 2*(a*(3*u+1))^2 [MOD d^2] := by
    have h := congrArg (fun n : ℕ => n%d^2) he
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using h
  have hl : d ≤ d^2 := Nat.le_self_pow (by decide : 2≠0) _
  have ht : 3*i+1=3*u+1 := unique_square (k:=k) hc (by omega) (by omega)
    (show 3*i+1 < d^2 by omega) (show 3*u+1 < d^2 by omega) hm
  rw [ht] at he
  have hs := Nat.mul_left_cancel (show 0 < d^2 by unfold d; positivity) (Nat.add_left_cancel he)
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

/-- Many distinct inputs outside the family with high 3-adic valuation.
For d = 3^k there are d³/3 such inputs in [d⁴,5d⁴]. Each has more
than (d-3)/4 tuples, with the division rounded down. -/
theorem large_family (k : ℕ) (hk : 6 ≤ k) :
    let d := 3^k
    ∃ U : Finset ℕ, 3*U.card=d^3 ∧ ∀ n ∈ U,
      d^4 ≤ n ∧ n ≤ 5*d^4 ∧ 16777216 ≤ n ∧ Odd n ∧ ¬3 ∣ n ∧
      ∃ S : Finset (ℕ × ℕ × ℕ × ℕ),
        (∀ x z d m : ℕ, (x,z,d,m) ∈ S ↔ Good x ∧ Good z ∧ Good d ∧ 0 < d ∧
      1 < m ∧ m ≤ (2*d+1)^2 ∧ (m%8=1 ∨ m%8=3) ∧ n = 2*x^2+z^2+d^2*m)
        ∧ n.log2 < S.card ∧ (d-3)/4 < S.card := by
  intro d
  have hd : 256 ≤ d := (show 256 ≤ 3^6 by decide).trans
    (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hk)
  have hdiv : 3 ∣ d := dvd_pow_self _ (by omega : k≠0)
  let a := 2^d.log2
  have hc : Nat.Coprime 3 a := (show Nat.Coprime 3 2 by decide).pow_right _
  have ha : a ≤ d := Nat.log2_self_le (by omega)
  have hb : d < a*2 := by
    unfold a
    rw [← pow_succ]
    exact (Nat.log2_lt (by omega : d≠0)).mp (by omega)
  let R := range (d/3) ×ˢ range (d^2)
  let F := fun p : ℕ × ℕ => 2*(a*(3*p.1+1))^2+d^2*(d^2+2*p.2)
  refine ⟨R.image F,?_,?_⟩
  · rw [card_image_iff.mpr (distinct_inputs k a hc)]
    simp only [card_product,card_range]
    rw [← mul_assoc,Nat.mul_div_cancel' hdiv]
    ring
  intro n hn
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hn
  simp only [R,mem_product,mem_range] at hij
  let x := a*(3*i+1)
  let t := d^2+2*j
  have hg : Good d := (scale_powers k).2
  have hx : Good x := OMA.R_oeis_a389523_R2.scale (scale_powers d.log2).1
    (show 3*i+1 ≤ 2*a+1 by omega)
  have hx' : x ≤ d^2 := by
    rw [sq]
    exact Nat.mul_le_mul ha (by omega)
  have ht : Odd t := by
    have hdodd : Odd d := (show Odd (3:ℕ) by decide).pow
    have hodd : Odd (d^2) := hdodd.pow
    rw [Nat.odd_iff] at hodd ⊢
    unfold t
    omega
  have hlo : d^2 ≤ t := Nat.le_add_right _ _
  have hhi : t ≤ 3*d^2 := by unfold t;omega
  have hL : d^4 ≤ 2*x^2+d^2*t := by nlinarith [Nat.mul_le_mul_left (d^2) hlo]
  have hU : 2*x^2+d^2*t ≤ 5*d^4 := by
    nlinarith [Nat.pow_le_pow_left hx' 2,Nat.mul_le_mul_left (d^2) hhi]
  have hp : Odd (2*x^2+d^2*t) := by
    have hodd : Odd d := (show Odd (3:ℕ) by decide).pow
    have hs := (show Odd (d^2) from hodd.pow).mul ht
    rw [Nat.odd_iff] at hs ⊢
    omega
  have hn : ¬3 ∣ (2*x^2+d^2*t) := by
    have hc' : Nat.Coprime 3 x := hc.mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega))
    have hc'' : Nat.Coprime 3 (2*x^2) := (show Nat.Coprime 3 2 by decide).mul_right (hc'.pow_right 2)
    have hv : 3 ∣ d^2*t := dvd_mul_of_dvd_left (hdiv.trans (dvd_pow_self _ (by decide : 2≠0))) _
    have := Nat.prime_three.coprime_iff_not_dvd.mp hc''
    omega
  have hmin : 16777216 ≤ d^4 := (by decide : 16777216 ≤ 256^4).trans (Nat.pow_le_pow_left hd 4)
  obtain ⟨S,hS⟩ := exists_table (2*x^2+d^2*t)
  exact ⟨hL,hU,hmin.trans hL,hp,hn,S,hS,
    translated_band _ S hS x d t hd hx hg rfl ht hx' hlo (by nlinarith)⟩

end OMA.R_oeis_a389523_R2_H1_R1
