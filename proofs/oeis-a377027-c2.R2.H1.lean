import OMAReductions.R_oeis_a377027_c2_R2

/-!
# A377027: many prime factors are forced in every long prefix

Source: https://oeis.org/A377027
Credit: @retiredrats

Break a prefix at copies and ones. Between these positions the value at
least doubles at each step. There is at most one copy per distinct value,
and the visits to 1 give consecutive integers as outputs. Thus a prefix
of length N < 2^L contains at least N/(3L) different values.

If all prime divisors lie in a set P, splitting off squares bounds the
number of such values by √N times the product of (1+1/√p) over P.
This applies to all actual divisors, including primes not yet seen
as terms. Combining the bounds gives a logarithmic lower bound on
their total reciprocal-square-root weight.
-/

namespace PrimeMass377

open Finset OMA.S_oeis_a377027_c2 OMA.R_oeis_a377027_c2_R2

private def fresh (a : ℕ → ℕ) (n : ℕ) := {i ∈ Icc 1 n | count a i (a i) = 1}
private def starts (a : ℕ → ℕ) (n : ℕ) :=
  {i ∈ Icc 1 n | a i = 1} ∪ (fresh a n).image (fun t => t+1)

private lemma fresh_le (a : ℕ → ℕ) (n : ℕ) :
    #(fresh a n) ≤ #((Icc 1 n).image a) := by
  have f (i j : ℕ) (hi : i ∈ fresh a n) (hj : j ∈ fresh a n)
      (h : a i = a j) (le : i ≤ j) : i = j := by
    have hc : #{t ∈ Icc 1 j | a t = a j} ≤ 1 := le_of_eq (mem_filter.mp hj).2
    have bi := (mem_Icc.mp (mem_filter.mp hi).1).1
    have bj := (mem_Icc.mp (mem_filter.mp hj).1).1
    exact card_le_one.mp hc i (mem_filter.mpr ⟨mem_Icc.mpr ⟨bi,le⟩,h⟩)
      j (mem_filter.mpr ⟨mem_Icc.mpr ⟨bj,le_rfl⟩,rfl⟩)
  apply card_le_card_of_injOn a
  · exact fun i hi => mem_image.mpr ⟨i,(mem_filter.mp hi).1,rfl⟩
  · intro i hi j hj h
    rcases le_total i j with l|l
    · exact f i j hi hj h l
    · exact (f j i hj hi h.symm l).symm

private lemma starts_le {a : ℕ → ℕ} (ha : IsA377027 a) (n : ℕ) (hn : 0 < n) :
    #(starts a n) ≤ 3 * #((Icc 1 n).image a) := by
  let S := (Icc 1 n).image a
  have hOne : count a n 1 ≤ #S + 1 := by
    have sub : Icc 1 (count a n 1) ⊆ insert (a (n+1)) S := by
      intro m hm
      obtain ⟨l,h⟩ := mem_Icc.mp hm
      obtain ⟨j,hj,b,r⟩ := seen ha n m l h
      by_cases e : j = n+1
      · exact mem_insert.mpr (Or.inl (by rw [e] at r; exact r.symm))
      · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,by omega⟩,r⟩))
    have h := (card_le_card sub).trans (card_insert_le _ _)
    simpa using h
  have hp : 1 ≤ #S := card_pos.mpr ⟨a 1,mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩,rfl⟩⟩
  have hf : #((fresh a n).image (fun t => t+1)) ≤ #S := card_image_le.trans (fresh_le a n)
  unfold starts
  refine (card_union_le _ _).trans ?_
  change count a n 1 + _ ≤ 3 * #S
  omega

private lemma traceStart {a : ℕ → ℕ} (ha : IsA377027 a) (n i : ℕ)
    (hi : 1 ≤ i) (h : i ≤ n) : ∃ j ∈ starts a n, j ≤ i ∧ 2^(i-j) ≤ a i := by
  induction i with
  | zero => omega
  | succ t ih =>
    by_cases e : a (t+1) = 1
    · exact ⟨t+1,mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,h⟩,e⟩),le_rfl, by simp [e]⟩
    have ht : 1 ≤ t := by
      by_contra! h'
      obtain rfl : t = 0 := by omega
      exact e ha.1
    by_cases q : count a t (a t) = 1
    · have ht' : t ∈ fresh a n := mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,by omega⟩,q⟩
      exact ⟨t+1,mem_union_right _ (mem_image.mpr ⟨t,ht',rfl⟩),le_rfl,
        by simpa using (basic ha (t+1) hi).1⟩
    have g : 2 ≤ count a t (a t) := by have := count_pos (a:=a) ht; omega
    have r := step ha t ht
    have d : count a t (a t)*a t ≤ t := le_of_not_gt (fun l => e (r.2.2 g l))
    obtain ⟨j,hj,le,b⟩ := ih ht (by omega)
    refine ⟨j,hj,by omega,?_⟩
    rw [r.2.1 g d,show t+1-j=t-j+1 by omega,pow_succ,mul_comm]
    exact Nat.mul_le_mul g b

private lemma many {a : ℕ → ℕ} (ha : IsA377027 a) (n L : ℕ) (hn : 0 < n) (hL : n < 2^L) :
    n ≤ 3 * #((Icc 1 n).image a) * L := by
  have sub : Icc 1 n ⊆ ((starts a n) ×ˢ range L).image (fun r => r.1+r.2) := by
    intro i hi
    obtain ⟨l,h⟩ := mem_Icc.mp hi
    obtain ⟨j,hj,b,e⟩ := traceStart ha n i l h
    have g : i-j < L := by
      by_contra! he
      exact (not_le_of_gt hL) ((Nat.pow_le_pow_right (by decide : 0<2) he).trans
        (e.trans ((basic ha i l).2.1.trans h)))
    exact mem_image.mpr ⟨(j,i-j),mem_product.mpr ⟨hj,mem_range.mpr g⟩,by dsimp;omega⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_product,card_range,Nat.card_Icc] at h
  exact (show n ≤ #(starts a n)*L by omega).trans (Nat.mul_le_mul_right L (starts_le ha n hn))

private lemma grouped (n : ℕ) (S P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hs : ∀ v ∈ S, 0 < v ∧ v ≤ n ∧ v.primeFactors ⊆ P) :
    (#S : ℝ) ≤ Real.sqrt n * Real.exp (∑ p ∈ P, (Real.sqrt p)⁻¹) := by
  let d := fun t : Finset ℕ => ∏ p ∈ t, p
  let row := fun t : Finset ℕ =>
    (Icc 1 (n / d t).sqrt).image (fun b => b^2*d t)
  have sub : S ⊆ P.powerset.biUnion row := by
    intro v hv
    obtain ⟨l,u,h⟩ := hs v hv
    obtain ⟨a,b,e,sf⟩ := Nat.sq_mul_squarefree v
    have da : a ∣ v := ⟨b^2, by rw [← e,mul_comm]⟩
    have ht := (Nat.primeFactors_mono da l.ne').trans h
    have eq : d a.primeFactors = a := Nat.prod_primeFactors_of_squarefree sf
    refine mem_biUnion.mpr ⟨a.primeFactors,mem_powerset.mpr ht,mem_image.mpr ⟨b,?_,?_⟩⟩
    · rw [eq,mem_Icc, Nat.le_sqrt']
      have pos : 0 < b ∧ 0 < a := by
        constructor <;> by_contra! g <;> simp [show _ = 0 from Nat.eq_zero_of_le_zero g] at e <;> omega
      exact ⟨pos.1, (Nat.le_div_iff_mul_le pos.2).mpr (by omega)⟩
    · rw [eq,e]
  have bound (t : Finset ℕ) (ht : t ∈ P.powerset) :
      (#(row t) : ℝ) ≤ Real.sqrt n * ∏ p ∈ t, (Real.sqrt p)⁻¹ := by
    have hd : 0 < d t := prod_pos fun i hi => (hp i (mem_powerset.mp ht hi)).pos
    have hc : #(row t) ≤ (n / d t).sqrt := card_image_le.trans (by simp)
    have he := (Nat.mul_le_mul_right (d t) (Nat.sqrt_le' (n / d t))).trans (Nat.div_mul_le_self _ _)
    have he' : (((n / d t).sqrt:ℝ)^2 * (d t:ℝ)) ≤ n := by exact_mod_cast he
    have he'' := Real.sqrt_le_sqrt he'
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at he''
    have eq : (∏ p ∈ t, (Real.sqrt p)⁻¹) = (Real.sqrt (d t))⁻¹ := by
      unfold d
      rw [Nat.cast_prod, Real.sqrt_prod _ (by intros; positivity), prod_inv_distrib]
    rw [eq, ← div_eq_mul_inv]
    apply (show (#(row t):ℝ) ≤ (n/d t).sqrt by exact_mod_cast hc).trans
    exact (le_div_iff₀ (by positivity : 0 < Real.sqrt (d t))).mpr he''
  have hle : #S ≤ ∑ t ∈ P.powerset, #(row t) := (card_le_card sub).trans card_biUnion_le
  calc
    (#S:ℝ) ≤ ∑ t ∈ P.powerset, (#(row t):ℝ) := by exact_mod_cast hle
    _ ≤ ∑ t ∈ P.powerset, Real.sqrt n * ∏ p ∈ t, (Real.sqrt p)⁻¹ := sum_le_sum bound
    _ = Real.sqrt n * ∏ p ∈ P, (1+(Real.sqrt p)⁻¹) := by rw [← mul_sum,prod_one_add]
    _ ≤ _ := by
      rw [Real.exp_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply prod_le_prod (fun _ _ => by positivity)
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _

private lemma factor (k : ℕ) : 3*(16*(k+1)+1) < 2^(4*k+8) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4*(k+1)+8=4*k+8+4 by omega,pow_add]
    omega

private lemma growth (k n D : ℕ) (hn : n = 2^(16*(k+1)))
    (hc : n ≤ 3*D*(16*(k+1)+1)) (W : ℝ) (h : (D:ℝ) ≤ Real.sqrt n * Real.exp W) :
    2*(k:ℝ) ≤ W := by
  by_contra! he
  have hpow : Real.sqrt n = (2:ℝ)^(8*(k+1)) := by
    have sqn : n = (2^(8*(k+1)))^2 := by rw [← pow_mul, hn]; congr 1; omega
    rw [sqn, Nat.cast_pow, Real.sqrt_sq (by positivity)]
    push_cast
    rfl
  have hex : Real.exp W ≤ (2:ℝ)^(4*k) := by
    have e : Real.exp 1 ≤ (2:ℝ)^2 := by linarith [Real.exp_one_lt_d9]
    refine (Real.exp_le_exp.mpr he.le).trans ?_
    rw [show 2*(k:ℝ) = ((2*k:ℕ):ℝ)*1 by push_cast; ring, Real.exp_nat_mul]
    have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) e (2*k)
    rw [← pow_mul, show 2*(2*k)=4*k by omega] at hh
    exact hh
  rw [hpow] at h
  have hD : D ≤ 2^(8*(k+1)+4*k) := by
    have hh := h.trans (mul_le_mul_of_nonneg_left hex (by positivity))
    rw [← pow_add] at hh
    exact_mod_cast hh
  have lt : 3*D*(16*(k+1)+1) < n := calc
    _ = 3*(16*(k+1)+1)*D := by ring
    _ ≤ 3*(16*(k+1)+1)*2^(8*(k+1)+4*k) := Nat.mul_le_mul_left _ hD
    _ < 2^(4*k+8)*2^(8*(k+1)+4*k) := Nat.mul_lt_mul_of_pos_right (factor k) (by positivity)
    _ = n := by rw [← pow_add, hn]; congr 1; omega
  exact (not_lt_of_ge hc) lt

private lemma quantitative {a : ℕ → ℕ} (ha : IsA377027 a) (k n : ℕ)
    (he : n=2^(16*(k+1))) :
    let S := (Icc 1 n).image a
    2*(k:ℝ) ≤ ∑ p ∈ S.biUnion Nat.primeFactors, (Real.sqrt p)⁻¹ := by
  intro S
  have hn : 0 < n := by rw [he]; positivity
  have hl : n < 2^(16*(k+1)+1) := by rw [pow_succ, ← he]; omega
  have hm := many ha n _ hn hl
  refine growth k n (#S) he hm _ (grouped n S _ ?_ ?_)
  · intro p hp
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp hx).1
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨l,h⟩ := mem_Icc.mp hi
    obtain ⟨lb,ub,_⟩ := basic ha i l
    exact ⟨lb, ub.trans h,fun p hp => mem_biUnion.mpr ⟨a i,mem_image.mpr ⟨i,hi,rfl⟩,hp⟩⟩

end PrimeMass377

open PrimeMass377

theorem OMA.solution : OMA.R_oeis_a377027_c2_R2.H1 := by
  intro a ha k
  exact quantitative ha k (2^(16*(k+1))) rfl
