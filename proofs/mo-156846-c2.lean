import OMAStatements.S_mo_156846_c2
import Mathlib
open OMA.S_mo_156846_c2 Finset Matrix
namespace MarkovFormula

lemma hs (p i : ℕ) : H p (i+1) = H p i + 1 / ((i:ℝ)+1)^p := by
  unfold H
  rw [show Icc 1 (i+1) = insert (i+1) (Icc 1 i) by ext; simp; omega, sum_insert (by simp)]
  push_cast
  ring

@[simp] lemma hz (p : ℕ) : H p 0 = 0 := by simp [H]

lemma hr (n : ℕ) : ∑ i ∈ range n, 1 / ((i:ℝ)+1) = H 1 n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, hs, pow_one]

lemma sumH (n : ℕ) : ∑ i ∈ range (n+1), H 1 i = ((n:ℝ)+1)*H 1 n - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, hs, pow_one]
    push_cast
    field_simp
    ring

lemma sumHH (n : ℕ) :
    ∑ i ∈ range n, H 1 (i+1) / ((i:ℝ)+1) = (H 1 n ^ 2 + H 2 n)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, hs 1, hs 2, pow_one]
    field_simp
    ring

set_option maxHeartbeats 4000000 in
lemma conv (n : ℕ) :
    ∑ i ∈ range n, H 1 (n-i) / ((i:ℝ)+1) = H 1 (n+1)^2 - H 2 (n+1) := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    have aux : ∀ i ∈ range (n+1), H 1 (n+1-i) / ((i:ℝ)+1) =
        H 1 (n-i) / ((i:ℝ)+1) +
        (1/((i:ℝ)+1) + 1/(((n+1-1-i:ℕ):ℝ)+1))/((n:ℝ)+2) := by
      intro i hi
      simp only [mem_range] at hi
      rw [show n+1-i = n-i+1 by omega,hs,pow_one,Nat.add_sub_cancel]
      have ha : (0:ℝ) < (n:ℝ)-i+1 := by
        have : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hi
        linarith
      rw [Nat.cast_sub (by omega)]
      field_simp
      ring
    rw [sum_congr rfl aux, sum_add_distrib, ← sum_div, sum_add_distrib,
      sum_range_reflect (fun i => 1/((i:ℝ)+1)) (n+1),hr,
      sum_range_succ, ih, Nat.sub_self, hz, zero_div, add_zero, hs 1 (n+1),hs 2 (n+1)]
    rw [Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring, pow_one]
    field_simp
    ring

noncomputable def G (n i : ℕ) : ℝ :=
  (H 1 i - H 1 (n-i))^2 + H 2 i + H 2 (n-i)

set_option maxHeartbeats 4000000 in
lemma gdiff (n i : ℕ) (hi : i < n) :
    ((i:ℝ)+1)*(G n (i+1) - G n i) =
      2*((n:ℝ)+1)*((H 1 (i+1) - H 1 (n-i))/((n:ℝ)-i)) := by
  have ht : (0:ℝ) < (n:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  unfold G
  rw [show n-i=n-(i+1)+1 by omega,hs 1 i,hs 2 i,hs 1 (n-(i+1)),hs 2 (n-(i+1)),
    Nat.cast_sub (by omega), Nat.cast_succ,show (n:ℝ)-(i+1)+1=n-i by ring,pow_one,pow_one]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- Telescope the quadratic harmonic expression after reflecting its difference. -/
lemma sumG (n : ℕ) :
    ∑ i ∈ range (n+1), G n i = 4*((n:ℝ)+1)*H 2 n - 4*H 1 n := by
  let u := fun i : ℕ => H 1 (n-i)/((i:ℝ)+1) - H 1 (i+1)/((i:ℝ)+1)
  let F := fun i : ℕ => ((i:ℝ)+1)*G n i
  have he : ∀ i ∈ range n, F (i+1) - F i =
      G n (i+1) + 2*((n:ℝ)+1)*u (n-1-i) := by
    intro i hi
    simp only [mem_range] at hi
    have h := gdiff n i hi
    dsimp [F,u]
    rw [show n-(n-1-i)=i+1 by omega, show n-1-i+1=n-i by omega, Nat.cast_succ,
      Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,
      show (n:ℝ)-1-i+1=n-i by ring,←sub_div]
    linarith
  have h := sum_congr rfl he
  rw [sum_range_sub, sum_add_distrib, ←mul_sum, sum_range_reflect u] at h
  have hu : ∑ i ∈ range n, u i = H 1 (n+1)^2 - H 2 (n+1) - (H 1 n^2+H 2 n)/2 := by
    unfold u
    rw [sum_sub_distrib, conv, sumHH]
  rw [hu,hs 1 n,hs 2 n,pow_one] at h
  have gn : G n n = H 1 n ^2 + H 2 n := by simp [G]
  dsimp [F] at h
  rw [gn] at h
  rw [sum_range_succ']
  linear_combination (norm := (field_simp; ring)) -h


lemma reflect (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n+1), f (n-i) = ∑ i ∈ range (n+1), f i := by
  simpa only [Nat.add_sub_cancel] using sum_range_reflect f (n+1)

lemma symw (n : ℕ) (f : ℕ → ℝ) (h : ∀ i ≤ n, f (n-i) = f i) :
    ∑ i ∈ range (n+1), (i:ℝ)*f i = n/2 * ∑ i ∈ range (n+1), f i := by
  have a := reflect n (fun i => (i:ℝ)*f i)
  have e : ∀ i ∈ range (n+1), ((n-i:ℕ):ℝ)*f (n-i) = (n:ℝ)*f i - i*f i := by
    intro i hi
    have il := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [h i il,Nat.cast_sub il,sub_mul]
  rw [sum_congr rfl e,sum_sub_distrib,←mul_sum] at a
  linarith

lemma si (n : ℕ) : ∑ i ∈ range (n+1), (i:ℝ) = n*((n:ℝ)+1)/2 := by
  simpa [div_mul_eq_mul_div] using symw n (fun _ => 1) (by simp)

lemma cf (n : ℕ) : C n = 2 / ((n:ℝ)*(n+1)) * ((n:ℝ)+1-H 1 (n+1)) := by
  unfold C
  congr 1
  rw [show Icc 1 n = range (n+1) \ {0} by ext; simp; omega,
    sum_sdiff_eq_sub (by simp),sum_singleton]
  simp only [Nat.cast_zero,zero_div,sub_zero]
  have h : ∀ i ∈ range (n+1), (i:ℝ)/(i+1) = 1-1/((i:ℝ)+1) := by
    intro i _
    field_simp
    ring
  rw [sum_congr rfl h,sum_sub_distrib,hr]
  simp

set_option maxHeartbeats 4000000 in
/-- Center the solution by pairing indices i and n-i. -/
lemma wf (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range (n+1), (i:ℝ)*entry n i = 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let S := fun i : ℕ => H 1 i + H 1 (n-i)
  have sw := symw n S (by intro i hi; simp [S,Nat.sub_sub_self hi,add_comm])
  have gw := symw n (G n) (by
    intro i hi
    unfold G
    rw [Nat.sub_sub_self hi]
    ring)
  have ss : ∑ i ∈ range (n+1), S i = 2 * (((n:ℝ)+1)*H 1 n - n) := by
    unfold S
    rw [sum_add_distrib,reflect n (H 1),sumH]
    ring
  have e : ∀ i ∈ range (n+1), (i:ℝ)*entry n i =
      (1-1/((i:ℝ)+1)) - (1/(((n-i:ℕ):ℝ)+1)-1/((n:ℝ)+1)) -
      (H 1 n + H 1 i - H 1 (n-i))/(n:ℝ) -
      C n / 2 * ((i:ℝ)*S i) + ((i:ℝ)*G n i)/(2*n*(n+1)) + i*shift n := by
    intro i hi
    have il := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases h0 : i=0
    · simp [h0]
    have ip : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hp : (0:ℝ) < (n:ℝ)+1-i := by
      have : (i:ℝ) ≤ n := by exact_mod_cast il
      linarith
    unfold entry S G
    rw [Nat.cast_sub il,show (n:ℝ)-i+1=n+1-i by ring]
    field_simp
    ring
  rw [sum_congr rfl e]
  simp only [sum_add_distrib,sum_sub_distrib,←sum_div,←mul_sum,←sum_mul,
    reflect n (H 1),reflect n (fun i => 1/((i:ℝ)+1)),hr,sw,ss,gw,sumG,si,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  unfold shift
  rw [cf,hs 1 n,pow_one]
  field_simp
  ring


noncomputable def F (n i : ℕ) : ℝ :=
  (i:ℝ)*(entry n i - 1/((i:ℝ)+1) + C n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma step (n i : ℕ) (hi : i < n) :
    F n (i+1) - F n i = entry n (n-i) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hp : (0:ℝ) < (n:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  have hq : (0:ℝ) < (n:ℝ)+1-i := by linarith
  have e : F n i =
      - (i:ℝ)/(((n:ℝ)+1)*(n+1-i)) - (H 1 n + H 1 i - H 1 (n-i))/(n:ℝ)
      - C n / 2 * ((i:ℝ)*(H 1 i + H 1 (n-i))) +
      ((i:ℝ)*G n i)/(2*n*(n+1)) + i*shift n + i*C n := by
    by_cases hi0 : i = 0
    · simp [hi0,F]
    have ip : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi0
    unfold F entry G
    field_simp
    ring
  rw [e]
  unfold F entry G
  rw [cf,hs 1 n,pow_one]
  rw [Nat.sub_sub_self hi.le, Nat.cast_succ, Nat.cast_sub hi.le,
    show (n:ℝ)+1-(i+1)=n-i by ring,show (n:ℝ)+1-(n-i)=i+1 by ring,
    show n-i=n-(i+1)+1 by omega, hs 1 i,hs 2 i,hs 1 (n-(i+1)),hs 2 (n-(i+1)),
    Nat.cast_sub (by omega), Nat.cast_succ,show (n:ℝ)-(i+1)+1=n-i by ring,pow_one,pow_one]
  generalize shift n = s
  field_simp
  ring


lemma avg {n : ℕ} (i : Fin n) (w : ℕ → ℝ) :
    (P n *ᵥ (fun j => w (j.val+1))) i =
      (1/((i.val:ℝ)+1))*∑ j ∈ range (i.val+1), w (n-j) := by
  simp only [mulVec,dotProduct,P,of_apply,ite_mul,zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => if n ≤ i.val+j+1 then
    1/((i.val:ℝ)+1)*w (j+1) else 0) n]
  rw [←sum_range_reflect _ n]
  have he : ∀ j ∈ range n, (if n ≤ i.val + (n-1-j)+1 then
      1/((i.val:ℝ)+1)*w (n-1-j+1) else 0) =
      if j ∈ range (i.val+1) then 1/((i.val:ℝ)+1)*w (n-j) else 0 := by
    intro j hj
    simp only [mem_range] at *
    rw [show n-1-j+1=n-j by omega]
    split_ifs <;> first | rfl | omega
  rw [sum_congr rfl he,sum_ite_mem,inter_eq_right.mpr (range_mono i.isLt),mul_sum]

lemma rowSum {n : ℕ} (i : Fin n) : ∑ j, P n i j = 1 := by
  have h := avg i (fun _ => 1)
  simpa [mulVec,dotProduct, one_div, inv_mul_cancel₀ (show (i.val:ℝ)+1 ≠ 0 by positivity)] using h

set_option maxHeartbeats 4000000 in
lemma works (n : ℕ) (hn : 1 ≤ n) :
    (1 - P n) *ᵥ closedForm n = rhs n (C n) ∧ weight n ⬝ᵥ closedForm n = 0 := by
  constructor
  · rw [sub_mulVec,one_mulVec]
    ext i
    have he : ∑ j ∈ range (i.val+1), entry n (n-j) = F n (i.val+1) := by
      rw [sum_congr rfl (g := fun j => F n (j+1) - F n j)
        (fun j hj => (step n j (lt_of_lt_of_le (mem_range.mp hj) i.isLt)).symm),sum_range_sub]
      simp [F]
    rw [Pi.sub_apply]
    unfold closedForm rhs
    rw [avg i (entry n),he]
    unfold F
    rw [Nat.cast_succ]
    field_simp
    ring
  · unfold weight closedForm dotProduct
    have h := wf n hn
    rw [sum_range_succ'] at h
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ)+1)*entry n (i+1)) n]
    simpa using h


/-- Each row gives the last column positive weight, so a harmonic vector is constant. -/
lemma maximumRow {n : ℕ} (v : Fin n → ℝ) (k : ℝ)
    (e : ∀ i, v i - (P n *ᵥ v) i = k) (last : Fin n) (hl : last.val + 1 = n) :
    0 ≤ k ∧ (k = 0 → ∀ i, v i ≤ v last) := by
  obtain ⟨m,_,hm⟩ := exists_max_image univ v ⟨last,mem_univ last⟩
  have hp : ∀ j ∈ univ, 0 ≤ P n m j * (v m - v j) := by
    intro j hj
    apply mul_nonneg _ (sub_nonneg.mpr (hm j hj))
    simp only [P,of_apply]
    split <;> positivity
  have hs' : ∑ j, P n m j * (v m - v j) = k := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,rowSum,one_mul]
    exact e m
  refine ⟨hs' ▸ sum_nonneg hp, fun hk i => ?_⟩
  have hz' := (sum_eq_zero_iff_of_nonneg hp).mp (hs'.trans hk) last (mem_univ last)
  have hl' : P n m last ≠ 0 := by
    simp only [P,of_apply,if_pos (show n ≤ m.val + last.val + 1 by omega)]
    positivity
  exact (hm i (mem_univ _)).trans (sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left hl')).le

end MarkovFormula
open MarkovFormula

theorem OMA.solution : type_of% @OMA.S_mo_156846_c2.main := by
  intro n hn c w
  obtain ⟨eqn,normal⟩ := works n hn
  constructor
  · rintro ⟨e,h⟩
    let v := w - closedForm n
    let last : Fin n := ⟨n-1,by omega⟩
    have hl : last.val + 1 = n := by simp [last];omega
    have ev : ∀ i, v i - (P n *ᵥ v) i = C n - c := by
      rw [sub_mulVec,one_mulVec] at e eqn
      intro i
      have h1 := congrFun e i
      have h2 := congrFun eqn i
      simp only [Pi.sub_apply,rhs] at h1 h2
      unfold v
      rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply]
      linarith
    have en : ∀ i, (-v) i - (P n *ᵥ (-v)) i = -(C n - c) := by
      intro i
      rw [mulVec_neg,Pi.neg_apply,Pi.neg_apply,← ev i]
      ring
    obtain ⟨hp,hmax⟩ := maximumRow v _ ev last hl
    obtain ⟨hm,hmin⟩ := maximumRow (-v) _ en last hl
    have hc : C n - c = 0 := by linarith
    have hv : ∀ i, v i = v last := by
      intro i
      exact le_antisymm (hmax hc i) (neg_le_neg_iff.mp (hmin (by rw [hc,neg_zero]) i))
    have hv0 : weight n ⬝ᵥ v = 0 := by
      unfold v
      rw [dotProduct_sub,h,normal,sub_zero]
    have hw : 0 < ∑ i, weight n i := by
      apply sum_pos _ ⟨last,mem_univ _⟩
      intro i _
      unfold weight
      positivity
    unfold dotProduct at hv0
    rw [sum_congr rfl (g := fun i => weight n i * v last) (fun i _ => congrArg (weight n i * ·) (hv i))] at hv0
    rw [←sum_mul] at hv0
    have hlast := (mul_eq_zero.mp hv0).resolve_left hw.ne'
    refine ⟨(sub_eq_zero.mp hc).symm, ?_⟩
    ext i
    exact sub_eq_zero.mp ((hv i).trans hlast)
  · rintro ⟨rfl,rfl⟩
    exact ⟨eqn,normal⟩

