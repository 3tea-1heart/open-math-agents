import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H1.R1.H2.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H1.R1.H2
-- Credit: @kumagi

/-! Two consecutive edges force a large jump of a chosen factor. -/
namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1_H2_R1

open Finset

/-- The remaining paths have large factor displacements on most triples.
The orientation of each prime pair may be chosen independently. -/
def H1 : Prop := ∀ D : ℕ, 3 ≤ D → ∃ T : ℕ, ∀ L ≥ T, ¬ ∃ p q : ℕ → ℕ,
    (∀ i ≤ L, (p i).Prime ∧ (q i).Prime ∧ p i ≠ q i ∧
      L^D < p i ∧ L^D < q i ∧ p i*q i ≤ L^(3*D) ∧ (p i*q i)%24=23) ∧
    (∀ i < L, p (i+1)*q (i+1)+1 = (p i+1)*(q i+1)) ∧
    L^D * (p L*q L - p 0*q 0) < p 0*q 0 ∧
    ∀ B m : ℕ, 0 < B → 0 < m → 4*B*m ≤ L-1 →
      ∃ j : ℕ, j+m ≤ L-1 ∧ ∀ i : ℕ, j ≤ i → i < j+m →
        ∀ a x c : ℕ, (a = p i ∨ a = q i) →
        (x = p (i+1) ∨ x = q (i+1)) → (c = p (i+2) ∨ c = q (i+2)) →
        (B:ℤ) < 1 + |(x:ℤ)-a-1| + |(c:ℤ)-x-1|

/-- Nonparallelism for the shifted changes at two consecutive edges. -/
def H2 : Prop := ∀ a b x y c d : ℤ, a*b < x*y →
    a*b % 24 = 23 → x*y % 24 = 23 → c*d % 24 = 23 →
    x*y+1 = (a+1)*(b+1) → c*d+1 = (x+1)*(y+1) →
    (x-a-1)*(d-y-1) - (y-b-1)*(c-x-1) ≠ 0

lemma parallel {u v s t A B C E : ℤ} (h : A*u + B*v = -1)
    (k : C*s + E*t = -1) (e : u*t - v*s = 0) :
    (s = u ∧ t = v) ∨ (s = -u ∧ t = -v) := by
  let r := -(A*s+B*t)
  have h₁ : s = r*u := by
    dsimp [r]
    linear_combination s*h + B*e
  have h₂ : t = r*v := by
    dsimp [r]
    linear_combination t*h - A*e
  have unit : r * -(C*u+E*v) = 1 := by
    rw [h₁, h₂] at k
    linear_combination -k
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp unit with h' | h'
  · left; simpa [h'.1] using And.intro h₁ h₂
  · right; simpa [h'.1] using And.intro h₁ h₂

theorem H2_holds : H2 := by
  intro a b x y c d inc ma mx mc f g he
  have h : y*(x-a-1)+(a+1)*(y-b-1) = -1 := by linear_combination f
  have k : (y+1)*(c-x-1)+c*(d-y-1) = -1 := by linear_combination g
  rcases parallel h k he with ⟨r,w⟩ | ⟨r,w⟩
  · have ce : c = 2*x-a := by omega
    have de : d = 2*y-b := by omega
    rw [ce,de] at g
    have one : (2*(x-a)-1)*(2*(y-b)-1) = 1 := by linear_combination 2*g - 2*f
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp one with e | e
    · rw [show x-a-1 = 0 by omega, show y-b-1 = 0 by omega] at h
      norm_num at h
    · rw [show x = a by omega, show y = b by omega] at inc
      exact lt_irrefl _ inc
  · have eq : c*d = 2*(x*y)-a*b+4 := by
      rw [show c = a+2 by omega, show d = b+2 by omega]
      linear_combination -2*f
    omega

/-- The second coordinate may change arbitrarily. Its jumps are eliminated
using the two shifted product equations before taking absolute values. -/
lemma spread {x y u v s t K R : ℤ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < R)
    (box : x*y ≤ R^3) (hK : K = 1+|u| +|s|)
    (h : y*u+(x-u)*v = -1) (g : (y+1)*s+(x+1+s)*t = -1)
    (det : u*t-v*s ≠ 0) : min x y ≤ 4*K*R := by
  have hu := abs_nonneg u
  have hs := abs_nonneg s
  have hk : 1 ≤ K := by omega
  have ku : |u| ≤ K := by omega
  have ks : |s| ≤ K := by omega
  have lu := abs_le.mp ku
  have ls := abs_le.mp (show |s| ≤ K-1 by omega)
  rcases le_or_gt x (2*K) with e|e
  · exact (min_le_left x y).trans (by nlinarith)
  let A := x-u
  let C := x+1+s
  have aa : x ≤ 2*A := by dsimp [A]; omega
  have cc : x ≤ 2*C := by dsimp [C]; omega
  have ap : 0 < A := by omega
  have cp : 0 < C := by omega
  have ax : A ≤ 2*x := by dsimp [A]; omega
  have cx : C ≤ 2*x := by dsimp [C]; omega
  have ca : |C-A| ≤ K := by
    apply abs_le.mpr
    dsimp [C,A]
    have us := abs_le.mp (le_refl |u|)
    have ss := abs_le.mp (le_refl |s|)
    omega
  have key : (u*t-v*s)*A*C = -u*A*(1+s)+s*C+s*u*y*(C-A) := by
    dsimp [A,C]
    linear_combination u*(x-u)*g - s*(x+1+s)*h
  have bound : A*C ≤ K*(2*x)*K + K*(2*x) + K*K*y*K := by
    calc
      A*C ≤ |u*t-v*s| *A*C := by
        have z : 1 ≤ |u*t-v*s| := by have := abs_pos.mpr det; omega
        simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right z (show 0 ≤ A*C by positivity)
      _ = |-u*A*(1+s)+s*C+s*u*y*(C-A)| := by
        rw [← key, abs_mul, abs_mul, abs_of_pos ap, abs_of_pos cp]
      _ ≤ |-u*A*(1+s)| +|s*C| +|s*u*y*(C-A)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by
        simp only [abs_mul, abs_neg, abs_of_pos ap, abs_of_pos cp, abs_of_pos hy]
        have plus : |1+s| ≤ K := abs_le.mpr (by omega)
        gcongr
  have xx : x*x ≤ 16*K^3*x + 4*K^3*y := by
    have k2 : K ≤ K*K := by nlinarith
    have k3 : K*K ≤ K^3 := by nlinarith [mul_le_mul_of_nonneg_right k2 (show 0 ≤ K by omega)]
    have z := mul_le_mul aa cc hx.le (by positivity)
    linarith only [z,bound,mul_le_mul_of_nonneg_right k3 hx.le,
      mul_le_mul_of_nonneg_right (k2.trans k3) hx.le]
  let m := min x y
  have mx : m ≤ x := min_le_left _ _
  have my : m ≤ y := min_le_right _ _
  have mp : 0 ≤ m := le_min hx.le hy.le
  have cube : m^3 ≤ (4*K*R)^3 := by
    have k0 : 0 ≤ K^3 := by positivity
    have z : m*m ≤ x*x := by gcongr
    have b₁ : x*m ≤ R^3 := (mul_le_mul_of_nonneg_left my hx.le).trans box
    have b₂ : y*m ≤ R^3 := by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right mx hy.le).trans box
    linarith only [mul_le_mul_of_nonneg_right (z.trans xx) mp,
      mul_le_mul_of_nonneg_left b₁ k0,mul_le_mul_of_nonneg_left b₂ k0,
      mul_pos (show 0 < K^3 by positivity) (show 0 < R^3 by positivity)]
  exact le_of_not_gt fun e => (not_lt_of_ge cube) (pow_lt_pow_left₀ e (by positivity) (by decide))

lemma local_bound (det : H2) {a b x y c d R : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < R) (box : x*y ≤ R^3)
    (inc : a*b < x*y) (ma : a*b % 24 = 23) (mx : x*y % 24 = 23)
    (mc : c*d % 24 = 23) (f : x*y+1 = (a+1)*(b+1)) (g : c*d+1 = (x+1)*(y+1)) :
    (x*y : ℕ) * (((1 + |(x : ℤ) - a - 1| + |(c : ℤ) - x - 1| : ℤ) : ℝ)⁻¹) ≤
      4 * (R : ℝ) * (↑(x+y : ℕ) : ℝ) := by
  let K : ℤ := 1 + |(x : ℤ) - a - 1| + |(c : ℤ) - x - 1|
  have f' : (x:ℤ)*y+1 = (a+1:ℤ)*(b+1:ℤ) := by exact_mod_cast f
  have g' : (c:ℤ)*d+1 = (x+1:ℤ)*(y+1:ℤ) := by exact_mod_cast g
  have e := det a b x y c d (by exact_mod_cast inc) (by exact_mod_cast ma)
    (by exact_mod_cast mx) (by exact_mod_cast mc) f' g'
  have r : min (x:ℤ) (y:ℤ) ≤ 4*K*R :=
    spread (u := (x:ℤ)-a-1) (v := (y:ℤ)-b-1) (s := (c:ℤ)-x-1) (t := (d:ℤ)-y-1)
      (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hr)
      (by exact_mod_cast box) rfl (by linear_combination f') (by linear_combination g') e
  have low : (x:ℤ)*y ≤ min (x:ℤ) (y:ℤ) * (x+y:ℤ) := by
    rcases le_total (x:ℤ) (y:ℤ) with l|l
    · rw [min_eq_left l]; nlinarith [sq_nonneg (x:ℤ)]
    · rw [min_eq_right l]; nlinarith [sq_nonneg (y:ℤ)]
  have larger : (x:ℤ)*y ≤ 4*(R:ℤ)*(x+y:ℤ)*K := by
    linarith only [low, mul_le_mul_of_nonneg_right r (show (0:ℤ) ≤ x+(y:ℤ) by positivity)]
  have k0 : 0 < K := by dsimp [K]; positivity
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (show 0 < (K:ℝ) by positivity)).mpr
  exact_mod_cast larger

lemma small_exponents {D L N A M : ℕ} (hl : 0 < L) (box : N ≤ L^(3*D))
    (low : N ≤ M^2) (avg : L*M ≤ A) (cost : L^D*A < N) : 3 ≤ D := by
  by_contra! hd
  have b : N ≤ (L^D*L)^2 := by
    rw [← pow_succ, ← pow_mul]
    exact box.trans (Nat.pow_le_pow_right hl (by omega))
  have e : (L^D*L)*M < N := by
    rw [mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ avg) cost
  rcases le_total M (L^D*L) with h|h
  · nlinarith [Nat.mul_le_mul_right M h]
  · nlinarith [Nat.mul_le_mul_left (L^D*L) h]

lemma orient {a p q : ℕ} (h : a = p ∨ a = q) :
    ∃ b, a*b = p*q ∧ a+b = p+q ∧ (a+1)*(b+1) = (p+1)*(q+1) := by
  rcases h with rfl | rfl
  · exact ⟨q,rfl,rfl,rfl⟩
  · exact ⟨p,mul_comm _ _,add_comm _ _,mul_comm _ _⟩

/-- The choices can vary from triple to triple, even at shared rows. -/
theorem reciprocal_bound (det : H2) {L R : ℕ} (hr : 0 < R) (hl : 0 < L)
    (p q : ℕ → ℕ)
    (rows : ∀ i ≤ L, 0 < p i*q i ∧ p i*q i ≤ R^3 ∧ p i*q i % 24 = 23)
    (edge : ∀ i < L, p (i+1)*q (i+1)+1 = (p i+1)*(q i+1))
    (mono : ∀ i ≤ L, p 0*q 0 ≤ p i*q i)
    (inc : ∀ i < L, p i*q i < p (i+1)*q (i+1))
    (span : R * (∑ i ∈ range L, (p i + q i)) < p 0*q 0)
    (a x c : ℕ → ℕ) (choices : ∀ i < L-1, (a i = p i ∨ a i = q i) ∧
      (x i = p (i+1) ∨ x i = q (i+1)) ∧ (c i = p (i+2) ∨ c i = q (i+2))) :
    (∑ i ∈ range (L-1), ((1 + |(x i : ℤ) - a i - 1| +
      |(c i : ℤ) - x i - 1| : ℤ) : ℝ)⁻¹) < 4 := by
  let N : ℝ := ↑(p 0*q 0)
  have np : 0 < N := by dsimp only [N]; exact_mod_cast (rows 0 (by omega)).1
  let K (i : ℕ) : ℤ := 1 + |(x i : ℤ)-a i-1| + |(c i : ℤ)-x i-1|
  have point (i : ℕ) (hi : i < L-1) :
      N * (K i : ℝ)⁻¹ ≤ 4 * (R:ℝ) * (↑(p (i+1)+q (i+1)) : ℝ) := by
    obtain ⟨ha,hx,hc⟩ := choices i hi
    obtain ⟨b,m₀,_,f₀⟩ := orient ha
    obtain ⟨y,m₁,s₁,f₁⟩ := orient hx
    obtain ⟨d,m₂,_,_⟩ := orient hc
    obtain ⟨pos,box,rem⟩ := rows (i+1) (by omega)
    rw [← m₁] at pos box rem
    have pp := Nat.pos_of_mul_pos_right pos
    have qq := Nat.pos_of_mul_pos_left pos
    have e := local_bound (a := a i) (b := b) (c := c i) (d := d) det pp qq hr box
      (by rw [m₀,m₁]; exact inc i (by omega))
      (by rw [m₀]; exact (rows i (by omega)).2.2) rem
      (by rw [m₂]; exact (rows (i+2) (by omega)).2.2)
      (by rw [m₁,f₀]; exact edge i (by omega))
      (by rw [m₂,f₁]; exact edge (i+1) (by omega))
    rw [m₁,s₁] at e
    have le : N ≤ ↑(p (i+1)*q (i+1)) := by dsimp only [N]; exact_mod_cast mono (i+1) (by omega)
    have nonneg : 0 ≤ (K i : ℝ)⁻¹ := by dsimp [K]; positivity
    exact (mul_le_mul_of_nonneg_right le nonneg).trans e
  have sub : R*(∑ i ∈ range (L-1), (p (i+1)+q (i+1))) < p 0*q 0 := by
    have eq := sum_range_succ' (fun i => p i+q i) (L-1)
    rw [Nat.sub_add_cancel hl] at eq
    rw [eq] at span
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) span
  apply lt_of_mul_lt_mul_left _ np.le
  rw [mul_sum]
  refine (sum_le_sum (fun i hi => point i (mem_range.mp hi))).trans_lt ?_
  rw [← mul_sum, ← Nat.cast_sum]
  have sub' : (R:ℝ)*↑(∑ i ∈ range (L-1), (p (i+1)+q (i+1))) < N := by
    dsimp only [N]; exact_mod_cast sub
  linarith only [sub']

lemma gap {n B m : ℕ} (hB : 0 < B) (fit : 4*B*m ≤ n)
    (w : ℕ → ℝ) (pos : ∀ i, 0 ≤ w i) (total : ∑ i ∈ range n, w i < 4) :
    ∃ j : ℕ, j+m ≤ n ∧ ∀ i, j ≤ i → i < j+m → w i < (B:ℝ)⁻¹ := by
  by_contra! bad
  have pick (r : ℕ) (hr : r ∈ range (4*B)) :
      ∃ i, r*m ≤ i ∧ i < r*m+m ∧ (B:ℝ)⁻¹ ≤ w i := by
    apply bad
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right m (mem_range.mp hr)).trans fit
  choose! f hf using pick
  have disj (r s : ℕ) (hr : r ∈ range (4*B)) (hs : s ∈ range (4*B))
      (lt : r < s) : f r < f s := by
    apply lt_of_lt_of_le (hf r hr).2.1
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right m lt).trans (hf s hs).1
  have inj : Set.InjOn f (range (4*B)) := by
    intro r hr s hs eq
    rcases lt_trichotomy r s with e|e|e
    · exact ((disj r s hr hs e).ne eq).elim
    · exact e
    · exact ((disj s r hs hr e).ne eq.symm).elim
  have sub : (range (4*B)).image f ⊆ range n := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    apply lt_of_lt_of_le (hf r hr).2.1
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right m (mem_range.mp hr)).trans fit
  apply (not_le_of_gt total)
  calc
    (4:ℝ) = ∑ _i ∈ range (4*B), (B:ℝ)⁻¹ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      field_simp
    _ ≤ ∑ r ∈ range (4*B), w (f r) := sum_le_sum (fun r hr => (hf r hr).2.2)
    _ = ∑ i ∈ (range (4*B)).image f, w i := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1.H2 := by
  intro mobile det D _
  obtain ⟨T,avoid⟩ := mobile (max 3 D) (le_max_left _ _)
  refine ⟨T+1, ?_⟩
  rintro L hL ⟨p,q,pr,edge,cost⟩
  have hl : 0 < L := by omega
  have row (i : ℕ) (hi : i ≤ L) :
      0 < p i*q i ∧ p i*q i ≤ (L^D)^3 ∧ p i*q i % 24 = 23 := by
    obtain ⟨hp,hq,_,_,_,box,rem⟩ := pr i hi
    rw [← pow_mul, mul_comm D]
    exact ⟨Nat.mul_pos hp.pos hq.pos,box,rem⟩
  have step (i : ℕ) (hi : i < L) :
      p (i+1)*q (i+1) = p i*q i + (p i + q i) := by linear_combination edge i hi
  have inc (i : ℕ) (hi : i < L) : p i*q i < p (i+1)*q (i+1) := by
    rw [step i hi]
    have := (pr i hi.le).1.pos
    omega
  have walk (i : ℕ) (hi : i ≤ L) :
      p i*q i = p 0*q 0 + ∑ j ∈ range i, (p j+q j) := by
    induction i with
    | zero => simp
    | succ i ih => rw [step i hi, ih (by omega), sum_range_succ, add_assoc]
  have mono (i : ℕ) (hi : i ≤ L) : p 0*q 0 ≤ p i*q i := by
    rw [walk i hi]
    omega
  have orig := cost
  rw [walk L le_rfl, Nat.add_sub_cancel_left] at cost
  obtain ⟨i,hi,least⟩ := exists_min_image (range L) (fun j => p j+q j)
    ⟨0, mem_range.mpr hl⟩
  have avg : L*(p i+q i) ≤ ∑ j ∈ range L, (p j+q j) := by
    simpa using sum_le_sum (s := range L) least
  have low : p 0*q 0 ≤ (p i + q i)^2 := by
    refine (mono i (mem_range.mp hi).le).trans ?_
    nlinarith
  have hd := small_exponents hl (pr 0 (by omega)).2.2.2.2.2.1 low avg cost
  rw [max_eq_right hd] at avoid
  refine avoid L (by omega) ⟨p,q,pr,edge,orig,?_⟩
  intro B m hB _ fit
  let valid (i a x c : ℕ) := (a = p i ∨ a = q i) ∧
    (x = p (i+1) ∨ x = q (i+1)) ∧ (c = p (i+2) ∨ c = q (i+2))
  let K (a x c : ℕ) : ℤ := 1 + |(x:ℤ)-a-1| + |(c:ℤ)-x-1|
  have pick (i : ℕ) : ∃ a x c, valid i a x c ∧
      ((∃ u v w, valid i u v w ∧ K u v w ≤ B) → K a x c ≤ B) := by
    by_cases h : ∃ u v w, valid i u v w ∧ K u v w ≤ B
    · obtain ⟨u,v,w,r,s⟩ := h
      exact ⟨u,v,w,r,fun _ => s⟩
    · exact ⟨p i,p (i+1),p (i+2),⟨.inl rfl,.inl rfl,.inl rfl⟩,fun e => (h e).elim⟩
  choose a x c prop using pick
  have sum := reciprocal_bound det (pow_pos hl D) hl p q row edge mono inc cost a x c
    (fun i _ => (prop i).1)
  obtain ⟨j,hj,good⟩ := gap hB fit (fun i => ((K (a i) (x i) (c i):ℝ))⁻¹)
    (by intro i; dsimp [K]; positivity) sum
  refine ⟨j,hj,?_⟩
  intro i lo hi u v w hu hv hw
  by_contra! small
  have e := (prop i).2 ⟨u,v,w,⟨hu,hv,hw⟩,small⟩
  have le : (K (a i) (x i) (c i) : ℝ) ≤ B := by exact_mod_cast e
  apply (good i lo hi).not_ge
  have pos : 0 < (K (a i) (x i) (c i) : ℝ) := by dsimp [K]; positivity
  simpa only [one_div] using one_div_le_one_div_of_le pos le

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1_H2_R1
