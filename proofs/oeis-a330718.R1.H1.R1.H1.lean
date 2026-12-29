import OMAReductions.R_oeis_a330718_R1_H1_R1

/-!
A330718, bounded prime branch. For every odd prime, including three, the
scaled sums at p^e and p agree to precision four. Pairing i with N-i gives
the two needed factors of N in the part away from p. In the rest, the
binomial ratio only needs precision two, since both the binomial factor
and the scaling factor separately supply another p. A factorial recurrence
then checks all prime indices through 300.

The weighted-sum identity, p-adic helpers, product expansion
and binomial scaling below come from oeis-a330718.R1.H1.R2.H1, including
the cited work of Deldor14 and Pampasgras on A332786. The formulas for
splitting the sum follow their weighted_lift. The declarations below use
a local namespace and minor edits for Lean linters. The scaling criterion
is from Deldor14's reduction oeis-a330718.R1.H1.R2.
https://github.com/Deldor14/open-math-agents/blob/ab4b15d83da7d09ea5ace021d1f9bee380f73f71/proofs/oeis-a332786.R1.H2.R1.H1.lean
https://github.com/Deldor14/open-math-agents/tree/f09c797242c19e66462ffa5fea16daf6058f4e81/supplements/2026-12-12
-/

namespace A330718Bounded
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L22-L22 (via LTS Wiki)
def weighted (n : ℕ) : ℚ := n*∑ j ∈ Icc 1 n, (1+(n.choose j:ℚ))/j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L24-L28 (via LTS Wiki)
private theorem choose_step (n k : ℕ) :
    (n.choose k:ℚ)/(k+1) = ((n+1).choose (k+1):ℚ)/(n+1) := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast Nat.add_one_mul_choose_eq n k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L30-L57 (via LTS Wiki)
private theorem identity_range (n : ℕ) :
    ∑ k ∈ range n, (1+(n.choose (k+1):ℚ))/(k+1) =
      2*∑ k ∈ range n, (2:ℚ)^k/(k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ∑ k ∈ range n, (1+((n+1).choose (k+1):ℚ))/(k+1) =
        ∑ k ∈ range n, (1+(n.choose (k+1):ℚ))/(k+1) +
        ∑ k ∈ range n, (n.choose k:ℚ)/(k+1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    have row : ∑ k ∈ range (n+1), (n.choose k:ℚ)/(k+1) = ((2:ℚ)^(n+1)-1)/(n+1) := by
      simp_rw [choose_step,← sum_div]
      congr 1
      have total : (∑ j ∈ range (n+1+1), ((n+1).choose j:ℚ)) = 2^(n+1) := by
        exact_mod_cast Nat.sum_range_choose (n+1)
      rw [sum_range_succ'] at total
      simp only [Nat.choose_zero_right,Nat.cast_one] at total
      linarith
    rw [sum_range_succ] at row
    rw [sum_range_succ,step,ih,sum_range_succ (fun k : ℕ => (2:ℚ)^k/(k+1))]
    simp only [Nat.choose_self,Nat.cast_succ] at *
    rw [pow_succ] at row
    linear_combination row

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L59-L72 (via LTS Wiki)
theorem weighted_eq (n : ℕ) : weighted n =
    2*n*∑ k ∈ Icc 1 n, (2:ℚ)^(k-1)/k := by
  have shift (f : ℕ → ℚ) : ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k+1) := by
    rw [show Icc 1 n = (range n).image (fun k => k+1) by
      ext k
      simp only [mem_Icc,mem_image,mem_range]
      constructor
      · intro h; exact ⟨k-1,by omega,by omega⟩
      rintro ⟨j,hj,rfl⟩; omega]
    exact sum_image (fun _ _ _ _ => Nat.add_right_cancel)
  unfold weighted
  rw [shift,shift]
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  rw [identity_range]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L81-L81 (via LTS Wiki)
def Deep (p : ℕ) (e : ℤ) (x : ℚ) : Prop := x=0 ∨ e ≤ padicValRat p x

section
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L86-L87 (via LTS Wiki)
omit [Fact p.Prime] in
theorem Deep.weaken (h : Deep p a x) (le : b≤a) : Deep p b x :=
  h.imp_right fun v => le.trans v

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L90-L97 (via LTS Wiki)
theorem Deep.add (h : Deep p a x) (g : Deep p a y) : Deep p a (x+y) := by
  rcases h with rfl|hx
  · simpa using g
  rcases g with rfl|hy
  · exact Or.inr (by simpa using hx)
  by_cases z : x+y=0
  · exact Or.inl z
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add z))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L99-L99 (via LTS Wiki)
omit [Fact p.Prime] in
theorem Deep.neg (h : Deep p a x) : Deep p a (-x) := by simpa [Deep] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L100-L101 (via LTS Wiki)
theorem Deep.sub (h : Deep p a x) (g : Deep p a y) : Deep p a (x-y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L103-L108 (via LTS Wiki)
theorem Deep.mul (h : Deep p a x) (g : Deep p b y) : Deep p (a+b) (x*y) := by
  by_cases x0 : x=0
  · simp [x0,Deep]
  by_cases y0 : y=0
  · simp [y0,Deep]
  exact Or.inr (by rw [padicValRat.mul x0 y0]; exact add_le_add (h.resolve_left x0) (g.resolve_left y0))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L110-L117 (via LTS Wiki)
theorem deep_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (a : ℤ)
    (h : ∀ i ∈ s, Deep p a (f i)) : Deep p a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Deep]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L119-L119 (via LTS Wiki)
theorem deep_nat (p n : ℕ) : Deep p 0 n := Or.inr (zero_le_padicValRat_of_nat _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L120-L123 (via LTS Wiki)
theorem deep_dvd {n t : ℕ} (h : p^t ∣ n) : Deep p t n := by
  rcases (padicValNat_dvd_iff t n).mp h with rfl|le
  · exact Or.inl (by simp)
  exact Or.inr (by simpa only [padicValRat.of_nat,Nat.cast_le] using le)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L125-L126 (via LTS Wiki)
theorem inv_unit {n : ℕ} (h : ¬ p ∣ n) : Deep p 0 (n:ℚ)⁻¹ :=
  Or.inr (by simp [padicValRat.inv,padicValNat.eq_zero_of_not_dvd h])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L128-L129 (via LTS Wiki)
theorem Deep.times_unit (h : Deep p a x) (g : Deep p 0 y) : Deep p a (x*y) := by
  simpa only [add_zero] using h.mul g

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L131-L136 (via LTS Wiki)
theorem deep_of_mul_unit {x y : ℚ} (h : Deep p a (x*y)) (u : padicValRat p y=0) (hy : y ≠ 0) :
    Deep p a x := by
  by_cases hx : x=0
  · exact Or.inl hx
  have v := h.resolve_left (mul_ne_zero hx hy)
  exact Or.inr (by simpa only [padicValRat.mul hx hy,u,add_zero] using v)

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L168-L186 (via LTS Wiki)
theorem sum_filter_reflect {R : Type*} [AddCommMonoid R] (p N : ℕ) (hpN : p ∣ N) (f : ℕ → R) :
    ∑ k ∈ (range N).filter (fun k => ¬ p ∣ k), f (N - k) =
      ∑ k ∈ (range N).filter (fun k => ¬ p ∣ k), f k := by
  have hmem : ∀ k ∈ (range N).filter (fun k => ¬ p ∣ k),
      N - k ∈ (range N).filter (fun k => ¬ p ∣ k) := by
    intro k hk
    obtain ⟨hkN, hpk⟩ := Finset.mem_filter.1 hk
    have hkN' := Finset.mem_range.1 hkN
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hpk (dvd_zero p)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun h => hpk ?_⟩
    have h2 := Nat.dvd_sub hpN h
    rwa [Nat.sub_sub_self hkN'.le] at h2
  have hinv : ∀ k ∈ (range N).filter (fun k => ¬ p ∣ k), N - (N - k) = k := by
    intro k hk
    have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    omega
  exact Finset.sum_nbij' (fun k => N - k) (fun k => N - k) hmem hmem hinv hinv (fun _ _ => rfl)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L278-L278 (via LTS Wiki)
def unitsBelow (p L : ℕ) := (range L).filter (fun i => ¬ p ∣ i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L310-L317 (via LTS Wiki)
theorem reflect_unit {p L i : ℕ} (period : p ∣ L) (hi : i ∈ unitsBelow p L) :
    i < L ∧ 0 < i ∧ ¬ p ∣ i ∧ ¬ p ∣ L-i := by
  obtain ⟨l,nd⟩ := mem_filter.mp hi
  have lt := mem_range.mp l
  have pos : 0 < i := by by_contra! h; exact nd (by rw [show i=0 by omega];exact dvd_zero _)
  refine ⟨lt,pos,nd,fun h => nd ?_⟩
  have := Nat.dvd_sub period h
  rwa [Nat.sub_sub_self lt.le] at this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L370-L384 (via LTS Wiki)
private theorem product_linear {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (e : ℤ) (he : 0 ≤ e) (h : ∀ i ∈ s, Deep p e (f i)) :
    Deep p e ((∏ i ∈ s, (1+f i))-1) ∧
    Deep p (e+e) ((∏ i ∈ s, (1+f i))-1-∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Deep]
  | @insert i s hi ih =>
    obtain ⟨le,quad⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have fi := h i (mem_insert_self _ _)
    have err := fi.mul le
    rw [prod_insert hi,sum_insert hi]
    constructor
    · convert (le.add fi).add (err.weaken (by omega)) using 1; ring
    convert quad.add err using 1; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L386-L386 (via LTS Wiki)
def shifted (p L A : ℕ) : ℚ := ∏ i ∈ unitsBelow p L, (1+(A:ℚ)/i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L448-L460 (via LTS Wiki)
private theorem choose_product (A L : ℕ) :
    (((A+L).choose L:ℕ):ℚ) = ∏ i ∈ Icc 1 L, (1+(A:ℚ)/i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have inc : Icc 1 (L+1)=insert (L+1) (Icc 1 L) := by ext i; simp; omega
    rw [inc,prod_insert (by simp),←ih]
    have eq := Nat.add_one_mul_choose_eq (A+L) L
    have rational : ((A:ℚ)+L+1)*((A+L).choose L:ℚ) =
        ((A+(L+1)).choose (L+1):ℚ)*((L:ℚ)+1) := by exact_mod_cast eq
    push_cast
    field_simp
    linarith only [rational]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L462-L492 (via LTS Wiki)
private theorem choose_scale {p : ℕ} (hp : 0 < p) (A L : ℕ) :
    ((p*(A+L)).choose (p*L):ℚ) =
      ((A+L).choose L:ℚ)*shifted p (p*L) (p*A) := by
  rw [mul_add,choose_product,choose_product]
  let S := Icc 1 (p*L)
  let f (i : ℕ) : ℚ := 1+(p*A:ℕ)/i
  have split := prod_filter_mul_prod_filter_not S (fun i => p ∣ i) f
  have yes : S.filter (fun i => p ∣ i) = (Icc 1 L).image (fun j => p*j) := by
    ext i
    simp only [S,mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨lo,hi⟩,j,rfl⟩
      exact ⟨j,⟨Nat.pos_of_mul_pos_left lo,(Nat.le_of_mul_le_mul_left hi hp)⟩,rfl⟩
    rintro ⟨j,⟨lo,hi⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hp lo,Nat.mul_le_mul_left _ hi⟩,dvd_mul_right _ _⟩
  have no : S.filter (fun i => ¬ p ∣ i) = unitsBelow p (p*L) := by
    ext i
    simp only [S,unitsBelow,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨⟨_,hi⟩,nd⟩
      exact ⟨lt_of_le_of_ne hi (fun e => nd (e ▸ dvd_mul_right p L)),nd⟩
    rintro ⟨lt,nd⟩
    exact ⟨⟨Nat.pos_of_ne_zero (fun e => nd (e ▸ dvd_zero _)),lt.le⟩,nd⟩
  change (∏ i ∈ S, f i) = _
  rw [←split,yes,no,prod_image (by intro j _ k _ h;exact Nat.eq_of_mul_eq_mul_left hp h)]
  congr 1
  apply prod_congr rfl
  intro i hi
  unfold f
  push_cast
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a330718.R1.H1.R2.lean#L247-L275 (via LTS Wiki)
theorem scale_test {p e k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
    (p : ℤ)^k ∣ x.num ↔
      (p : ℚ)^e * x = 0 ∨ (e:ℤ)+k ≤ padicValRat p ((p : ℚ)^e*x) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn : x.num ≠ 0 := by
    intro he
    apply hx
    simpa [he] using (Rat.num_div_den x).symm
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : (p:ℚ)^e*x ≠ 0 := mul_ne_zero (pow_ne_zero _ hpq) hx
  rw [or_iff_right hz, padicValRat.mul (pow_ne_zero _ hpq) hx,
    padicValRat.pow, padicValRat.self hp.one_lt, mul_one, padicValRat_def p x]
  constructor
  · intro hd
    have hnum := ((padicValInt_dvd_iff (p:=p) k x.num).mp hd).resolve_left hn
    have hn1 : (p : ℤ) ∣ x.num := (dvd_pow_self _ hk.ne').trans hd
    have hden : ¬ p ∣ x.den := by
      intro hq
      have ha : p ∣ x.num.natAbs := by
        obtain ⟨z,he⟩ := hn1
        rw [he, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_right p _
      exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd ha hq)
    rw [padicValNat.eq_zero_of_not_dvd hden]
    omega
  · intro h
    exact (padicValInt_dvd_iff (p:=p) k x.num).mpr (Or.inr (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L662-L662 (via LTS Wiki)
def total (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, ((2:ℚ)^k-2)/k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L663-L663 (via LTS Wiki)
def harm (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (k:ℚ)⁻¹

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L667-L677 (via LTS Wiki)
theorem identity (n : ℕ) : (n:ℚ)*total n=weighted n-2*(n:ℚ)*harm n := by
  rw [weighted_eq,total,harm]
  have eq : (∑ k ∈ Icc 1 n, ((2:ℚ)^k-2)/k) =
      2*(∑ k ∈ Icc 1 n,(2:ℚ)^(k-1)/k)-2*(∑ k ∈ Icc 1 n,(k:ℚ)⁻¹) := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have pos := (mem_Icc.mp hk).1
    have pw : (2:ℚ)^k=2^(k-1)*2 := by rw [←pow_succ, Nat.sub_add_cancel pos]
    rw [pw];ring
  rw [eq];ring

private def G (n i : ℕ) : ℚ := (n:ℚ)*((n.choose i:ℚ)-1)/i

private lemma form (n : ℕ) : (n:ℚ)*total n = ∑ i ∈ Icc 1 n, G n i := by
  rw [identity,weighted,harm,mul_sum,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold G; ring

section
variable {p : ℕ} [pr : Fact p.Prime]

/-- Reflection turns a symmetric numerator over i into a multiple of N.
The two applications with N=p*j and N=p^e contribute one and two p's. -/
private lemma reflected {N : ℕ} (p2 : p ≠ 2) (hp : p ∣ N) (f : ℕ → ℚ) (a : ℤ)
    (step : ∀ i ∈ unitsBelow p N, Deep p a (f i + f (N-i))) :
    Deep p a (∑ i ∈ unitsBelow p N, f i) := by
  have ref : (∑ i ∈ unitsBelow p N, f (N-i)) = ∑ i ∈ unitsBelow p N, f i :=
    sum_filter_reflect p N hp f
  have h := deep_sum (p := p) _ _ _ step
  rw [sum_add_distrib, ref, ← mul_two] at h
  have nd : ¬ p ∣ 2 := by
    intro hd
    exact p2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left pr.out.ne_one)
  have hz : padicValRat p (2 : ℚ) = 0 := by
    simpa using (show padicValRat p (2:ℕ) = 0 by
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd,Nat.cast_zero])
  exact deep_of_mul_unit h hz (by norm_num)

private lemma ratio_two {N A : ℕ} (p2 : p ≠ 2) (hp : p ∣ N) (hd : p ∣ A) :
    Deep p 2 (shifted p N A - 1) := by
  have hA : Deep p 1 A := deep_dvd (t := 1) (by rwa [pow_one])
  have hN : Deep p 1 N := deep_dvd (t := 1) (by rwa [pow_one])
  let f (i : ℕ) := (A:ℚ)/i
  have linear : Deep p 2 (∑ i ∈ unitsBelow p N, f i) := by
    apply reflected p2 hp
    intro i hi
    obtain ⟨hl,hi,hu,hv⟩ := reflect_unit hp hi
    have iz : (i:ℚ) ≠ 0 := by positivity
    have nz : (N:ℚ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
    have eq : f i + f (N-i) = (A:ℚ)*N*(i:ℚ)⁻¹*((N-i:ℕ):ℚ)⁻¹ := by
      unfold f
      rw [Nat.cast_sub hl.le]
      field_simp
      ring
    rw [eq]
    exact ((hA.mul hN).times_unit (inv_unit hu)).times_unit (inv_unit hv)
  have simple (i : ℕ) (hi : i ∈ unitsBelow p N) : Deep p 1 (f i) := by
    unfold f
    rw [div_eq_mul_inv]
    exact hA.times_unit (inv_unit (mem_filter.mp hi).2)
  have quad := (product_linear (p := p) _ f 1 (by decide) simple).2
  rw [show (1:ℤ)+1 = 2 by decide] at quad
  have h := quad.add linear
  rw [sub_add_cancel] at h
  exact h

private lemma units_four {N : ℕ} (p2 : p ≠ 2) (hp : p^2 ∣ N) :
    Deep p 4 (∑ i ∈ unitsBelow p N, G N i) := by
  have hd : p ∣ N := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hp
  have hN : Deep p 2 N := deep_dvd hp
  apply reflected p2 hd
  intro i hi
  obtain ⟨hl,hi,hu,hv⟩ := reflect_unit hd hi
  have iz : (i:ℚ) ≠ 0 := by positivity
  have nz : (N:ℚ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  have eq : G N i + G N (N-i) =
      (N:ℚ)*N*((N.choose i:ℚ)-1)*(i:ℚ)⁻¹*((N-i:ℕ):ℚ)⁻¹ := by
    unfold G
    rw [Nat.choose_symm hl.le,Nat.cast_sub hl.le]
    field_simp
    ring
  have hb : Deep p 0 ((N.choose i:ℚ)-1) :=
    (deep_nat p _).sub (by simpa using deep_nat p 1)
  rw [eq]
  exact (((hN.mul hN).times_unit hb).times_unit (inv_unit hu)).times_unit (inv_unit hv)

private lemma mult_four {e j : ℕ} (p2 : p ≠ 2) (hj : 0 < j) (hle : j ≤ p^e) :
    Deep p 4 (G (p*p^e) (p*j)-G (p^e) j) := by
  by_cases eq : j=p^e
  · simp [eq,G,Deep]
  have lt := lt_of_le_of_ne hle eq
  have nd : ¬ p^e ∣ j := fun h => lt.not_ge (Nat.le_of_dvd hj h)
  have vd : padicValNat p j < e :=
    lt_of_not_ge (fun h => nd ((padicValNat_dvd_iff_le hj.ne').mpr h))
  have vz : Deep p 1 ((p^e:ℕ)/(j:ℚ)) := by
    right
    rw [padicValRat.div (by exact_mod_cast (pow_pos pr.out.pos e).ne') (by positivity),
        padicValRat.of_nat,padicValNat.prime_pow,padicValRat.of_nat]
    omega
  have vc : Deep p 1 ((p^e).choose j:ℚ) :=
    deep_dvd (t := 1) (by rw [pow_one];exact pr.out.dvd_choose_pow hj.ne' eq)
  have r := ratio_two p2 (dvd_mul_right p j) (dvd_mul_right p (p^e-j))
  have cs := choose_scale pr.out.pos (p^e-j) j
  rw [Nat.sub_add_cancel hle] at cs
  have pn : (p:ℚ) ≠ 0 := by exact_mod_cast pr.out.ne_zero
  have jn : (j:ℚ) ≠ 0 := by positivity
  convert (vz.mul vc).mul r using 1
  · decide
  unfold G
  rw [cs]
  push_cast
  field_simp
  ring

end

-- The filtration of Icc used in the next lemma is adapted from weighted_lift.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a330718.R1.H1.R2.H1.lean#L609-L655 (via LTS Wiki)
private lemma advance {p : ℕ} [pr : Fact p.Prime] (p2 : p ≠ 2) {e : ℕ} (he : 1 ≤ e) :
    Deep p 4 ((p:ℚ)^(e+1)*total (p^(e+1)) - (p:ℚ)^e*total (p^e)) := by
  let n := p^e
  let S := Icc 1 (p*n)
  have yes : S.filter (fun i => p ∣ i) = (Icc 1 n).image (fun j => p*j) := by
    ext i
    simp only [S,mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨lo,hi⟩,j,rfl⟩
      exact ⟨j,⟨Nat.pos_of_mul_pos_left lo,Nat.le_of_mul_le_mul_left hi pr.out.pos⟩,rfl⟩
    rintro ⟨j,⟨lo,hi⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos pr.out.pos lo,Nat.mul_le_mul_left _ hi⟩,dvd_mul_right _ _⟩
  have no : S.filter (fun i => ¬ p ∣ i) = unitsBelow p (p*n) := by
    ext i
    simp only [S,unitsBelow,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨⟨_,hi⟩,nd⟩
      exact ⟨lt_of_le_of_ne hi (fun e => nd (e ▸ dvd_mul_right p n)),nd⟩
    rintro ⟨lt,nd⟩
    exact ⟨⟨Nat.pos_of_ne_zero (fun e => nd (e ▸ dvd_zero _)),lt.le⟩,nd⟩
  have dec := sum_filter_add_sum_filter_not S (fun i => p ∣ i) (G (p*n))
  rw [yes,no,sum_image (by intro a _ b _ h;exact Nat.eq_of_mul_eq_mul_left pr.out.pos h)] at dec
  have diff : Deep p 4 (∑ j ∈ Icc 1 n, (G (p*n) (p*j)-G n j)) := by
    apply deep_sum
    intro j hj
    exact mult_four p2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have hd : p^2 ∣ p*n := by
    unfold n
    rw [←pow_succ']
    exact pow_dvd_pow _ (by omega)
  rw [← Nat.cast_pow,← Nat.cast_pow, form,form,pow_succ' p,←dec]
  rw [sum_sub_distrib] at diff
  convert diff.add (units_four p2 hd) using 1
  ring

private lemma stable {p : ℕ} [pr : Fact p.Prime] (p2 : p ≠ 2) {e : ℕ} (he : 1 ≤ e) :
    Deep p 4 ((p:ℚ)^e*total (p^e) - (p:ℚ)*total p) := by
  induction e, he using Nat.le_induction with
  | base => simp [Deep]
  | succ e he ih => simpa only [sub_add_sub_cancel] using (advance p2 he).add ih

/-- U n = n! S(n), without reducing any fractions. -/
private def U : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n v => (n+1)*v+n.factorial*(2^(n+1)-2))

private lemma U_eq (n : ℕ) : (U n : ℚ) = n.factorial * total n := by
  induction n with
  | zero => simp [U,total]
  | succ n ih =>
    have hu : U (n+1) = (n+1)*U n+n.factorial*(2^(n+1)-2) := rfl
    have le : 2 ≤ 2^(n+1) := by rw [pow_succ];exact Nat.le_mul_of_pos_left _ (by positivity)
    rw [hu,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub le,ih,
        Nat.factorial_succ,total,total,sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    push_cast
    field_simp

private lemma finite_test : ∀ p : Fin 301, p.val.Prime → p.val ≠ 2 →
    ¬ p.val^4 ∣ U p.val := by decide +kernel

end A330718Bounded
open A330718Bounded

theorem OMA.solution : OMA.R_oeis_a330718_R1_H1_R1.H1 := by
  intro p e hb hp p2 he hd
  let : Fact p.Prime := ⟨hp⟩
  have hd4 : (p:ℤ)^4 ∣ (total (p^e)).num := by
    rw [Nat.cast_pow,←pow_mul] at hd
    exact (pow_dvd_pow _ (by omega : 4 ≤ e*2)).trans hd
  have dv := (scale_test (e:=0) hp (by decide : 0 < 4) (total (p^e))).mp hd4
  have h : Deep p 4 (total (p^e)) := by simpa [Deep] using dv
  have he' : Deep p 4 ((p:ℚ)^e*total (p^e)) := by
    rw [mul_comm,←Nat.cast_pow]
    exact h.times_unit (deep_nat p _)
  have hp' := he'.sub (stable p2 (by omega : 1 ≤ e))
  rw [sub_sub_cancel] at hp'
  have hu : Deep p 4 (U p : ℚ) := by
    rw [U_eq,←Nat.sub_add_cancel hp.pos,Nat.factorial_succ,Nat.sub_add_cancel hp.pos]
    push_cast
    rw [mul_right_comm]
    exact hp'.times_unit (deep_nat p _)
  apply finite_test ⟨p,by omega⟩ hp p2
  rcases hu with hz|hv
  · have hz' : U p = 0 := by exact_mod_cast hz
    change p^4 ∣ U p
    rw [hz']
    exact dvd_zero _
  rw [padicValRat.of_nat] at hv
  change p^4 ∣ U p
  exact (padicValNat_dvd_iff 4 (U p)).mpr (Or.inr (by omega))
