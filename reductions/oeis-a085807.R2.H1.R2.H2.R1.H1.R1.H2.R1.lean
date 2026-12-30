import OMAReductions.R_oeis_a085807_R2_H1_R2_H2_R1_H1_R1

/-!
-- Credit: @qtyan0721, assisted by OpenAI Codex (GPT-6).
The owner chose A085807. Codex developed and formalized the argument.
This proves the permutation-dependent cubic estimate from order 61 on
without any bound on displacement. The two finite ranges use different
methods in the working notes: bounded-inversion enumeration up to 20,
and a projected row-error estimate from 21 to 60. Neither finite
verification is asserted by this file. Zero displacement is settled here.
-/
namespace OMA.R_oeis_a085807_R2_H1_R2_H2_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a085807

/-- Small orders with nonzero energy, for direct enumeration. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → n ≤ 20 → f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    let S := ∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2
    0 < S → S / (n : ℝ)^2 ≤ 2 →
    3*((n:ℝ)-1)*(n-2:ℝ)*S < 5*n*((n:ℝ)^2+S) →
    ∀ x y : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    let X := fun i j => x i * x j * (toeplitzMatrix n id i j : ℝ) - 1
    let Y := fun i j => y i * y j * (toeplitzMatrix n f i j : ℝ) - 1
    (∀ i, ∑ j, X i j = 0) → (∀ j, ∑ i, X i j = 0) →
    (∀ i, ∑ j, Y i j = 0) → (∀ j, ∑ i, Y i j = 0) →
    (∑ i, ∑ j, X i j ^ 3) - (∑ i, ∑ j, Y i j ^ 3) ≤ (↑(if n ≤ 19 then n - 8 else n - 6) : ℝ)/8 * S

/-- Intermediate orders with nonzero energy, for interval estimates. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 20 < n → n ≤ 60 → f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    let S := ∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2
    0 < S → S / (n : ℝ)^2 ≤ 2 →
    3*((n:ℝ)-1)*(n-2:ℝ)*S < 5*n*((n:ℝ)^2+S) →
    ∀ x y : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    let X := fun i j => x i * x j * (toeplitzMatrix n id i j : ℝ) - 1
    let Y := fun i j => y i * y j * (toeplitzMatrix n f i j : ℝ) - 1
    (∀ i, ∑ j, X i j = 0) → (∀ j, ∑ i, X i j = 0) →
    (∀ i, ∑ j, Y i j = 0) → (∀ j, ∑ i, Y i j = 0) →
    (∑ i, ∑ j, X i j ^ 3) - (∑ i, ∑ j, Y i j ^ 3) ≤ (↑(if n ≤ 19 then n - 8 else n - 6) : ℝ)/8 * S

/- No enumeration is necessary at zero displacement. A rational test
   function separates two putative distinct diagonal scalings. -/
set_option maxHeartbeats 1200000 in
lemma same {n : ℕ} (f : ℕ → ℕ) (h0 : f 0 = 0)
    (s : (∑ d ∈ Ico 1 n, ((f d:ℝ)-d)^2) = 0)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    let X := fun i j => x i*x j*(toeplitzMatrix n id i j:ℝ)-1
    let Y := fun i j => y i*y j*(toeplitzMatrix n f i j:ℝ)-1
    (∀ i, ∑ j, X i j = 0) → (∀ j, ∑ i, X i j = 0) →
    (∀ i, ∑ j, Y i j = 0) → (∀ j, ∑ i, Y i j = 0) → X = Y := by
  intro X Y xr xc yr yc
  have lab (d : ℕ) (dlt : d < n) : f d = d := by
    by_cases h : d = 0
    · rw [h,h0]
    have u := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((f j:ℝ)-j))).mp s d
      (mem_Ico.mpr ⟨by omega,dlt⟩)
    exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp u)
  let v := fun i => (x i-y i)/(x i+y i)
  let E := fun i j => (v i+v j)*(X i j-Y i j)
  have fact (i j) : 0 ≤ E i j ∧ (E i j = 0 → X i j = Y i j) := by
    let d := ((i.val:ℤ)-j.val).natAbs
    have eq : X i j-Y i j = (v i+v j)*(((x i+y i)*(x j+y j)/2)*(d:ℝ)) := by
      have u := add_pos (hx i) (hy i)
      have w := add_pos (hx j) (hy j)
      simp only [X,Y,toeplitzMatrix,Int.cast_natCast,id_eq,v]
      change x i*x j*(d:ℝ)-1-(y i*y j*(f d:ℝ)-1) = _
      rw [lab d (by dsimp [d];omega)]
      field_simp
      ring
    unfold E
    constructor
    · rw [eq,←mul_assoc,←pow_two]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg
        (mul_pos (add_pos (hx _) (hy _)) (add_pos (hx _) (hy _))).le (by norm_num)) (Nat.cast_nonneg _))
    · intro h
      rcases mul_eq_zero.mp h with k|k
      · apply sub_eq_zero.mp
        rw [eq,k,zero_mul]
      · exact sub_eq_zero.mp k
  have vanish : (∑ i, ∑ j, E i j) = 0 := by
    have one (i) : (∑ j, v i*(X i j-Y i j)) = 0 := by rw [←mul_sum,sum_sub_distrib,xr,yr];ring
    have two (j) : (∑ i, v j*(X i j-Y i j)) = 0 := by rw [←mul_sum,sum_sub_distrib,xc,yc];ring
    simp only [E,add_mul,sum_add_distrib,one,zero_add]
    rw [sum_comm]
    simp only [two,sum_const_zero]
  funext i j
  exact (fact i j).2 ((sum_eq_zero_iff_of_nonneg (fun j _ => (fact i j).1)).mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun k _ => (fact i k).1)).mp
      vanish i (mem_univ _)) j (mem_univ _))

/- Radial and reflection bounds on the natural scaling. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
lemma geometry (n : ℕ) :
  let dis (i j : Fin n) : ℕ := ((i.val:ℤ)-j.val).natAbs
  let pad (x : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then x ⟨j,h⟩ else 0
  (∀ (x : Fin n → ℝ) (_hx : ∀ i, 0 < x i)
    (_hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
    (a : Fin n) (_ha : ∀ j, x j ≤ x a),
    ∀ k : ℕ, (k < a.val → pad x k ≤ pad x (k+1)) ∧
      (a.val ≤ k → pad x (k+1) ≤ pad x k)) ∧
    (∀ (_hn : 3 ≤ n) (x : Fin n → ℝ) (_hx : ∀ i, 0 < x i)
    (_hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n),
    ∀ j, x j.rev = x j) ∧
    (∀ (_hn : 61 ≤ n) (x : Fin n → ℝ) (_hx : ∀ i, 0 < x i)
    (_hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
    (a : Fin n) (_ha : ∀ j, x j ≤ x a),
    (n:ℝ)*x a^2 ≤ 9.3 ∧ x a*(∑ j, x j) ≤ 5.4 ∧ (∀ j, x a ≤ 2.7*x j) ∧ (n:ℝ)-1 ≤ 2*∑ j, x j/x a) := by
  intro dis pad
  have padExpr (x : Fin n → ℝ) (j : ℕ) : pad x j = if h : j < n then x ⟨j,h⟩ else 0 := rfl

  have shape (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (a : Fin n) (ha : ∀ j, x j ≤ x a) :
      ∀ k : ℕ, (k < a.val → pad x k ≤ pad x (k+1)) ∧
        (a.val ≤ k → pad x (k+1) ≤ pad x k) := by
    let r (i : ℕ) := ∑ j : Fin n, (((i:ℤ)-j.val).natAbs:ℝ)*x j
    have row (i : Fin n) : x i*r i.val = (n:ℝ) := hr i
    have np : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
    have rp (i : Fin n) : 0 < r i.val := pos_of_mul_pos_right (by rw [row]; exact np) (hx i).le
    have cvx (u v : ℕ) (le : u ≤ v) : r (u+1)+r v ≤ r u+r (v+1) := by
      unfold r
      rw [←sum_add_distrib,←sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [←add_mul,←add_mul]
      apply mul_le_mul_of_nonneg_right _ (hx j).le
      exact_mod_cast (show ((↑(u+1):ℤ)-j.val).natAbs+((v:ℤ)-j.val).natAbs ≤
        ((u:ℤ)-j.val).natAbs+((↑(v+1):ℤ)-j.val).natAbs by omega)
    have flip (i j : Fin n) (h : r j.val ≤ r i.val) : x i ≤ x j := by
      apply le_of_mul_le_mul_right _ (rp i)
      linarith only [row i,row j,mul_le_mul_of_nonneg_left h (hx j).le]
    have low (i : Fin n) : r a.val ≤ r i.val := by
      apply le_of_mul_le_mul_left _ (hx a)
      linarith only [row a,row i,mul_le_mul_of_nonneg_right (ha i) (rp i).le]
    intro k
    constructor
    · intro h
      rw [padExpr,padExpr,dif_pos (by omega : k < n),dif_pos (by omega : k+1 < n)]
      apply flip
      dsimp only
      have step := cvx k (a.val-1) (by omega)
      rw [show a.val-1+1 = a.val by omega] at step
      have l : r a.val ≤ r (a.val-1) := low ⟨a.val-1,by omega⟩
      linarith only [step,l]
    · intro h
      by_cases p : k+1 < n
      · rw [padExpr,padExpr,dif_pos p,dif_pos (by omega : k < n)]
        apply flip
        dsimp only
        have l : r a.val ≤ r (a.val+1) := low ⟨a.val+1,by omega⟩
        linarith only [cvx a.val k h,l]
      · rw [padExpr,dif_neg p,padExpr]
        split
        · exact (hx _).le
        · exact le_rfl

  have radius (i : Fin n) (r : ℕ) :
      (univ.filter (fun j : Fin n => dis i j ≤ r)).card ≤ 2*r+1 := by
    rw [← card_range (2*r+1)]
    refine card_le_card_of_injOn (fun j : Fin n => j.val+r-i.val) ?_ ?_
    · intro j hj
      have u := (mem_filter.mp hj).2
      unfold dis at u
      apply mem_range.mpr
      dsimp only
      omega
    · intro j hj k hk e
      have a := (mem_filter.mp hj).2
      have b := (mem_filter.mp hk).2
      unfold dis at a b
      dsimp only at e
      exact Fin.ext (by omega)

  have radial (i : Fin n) (x : Fin n → ℝ) (M : ℝ) (hm : 0 ≤ M)
      (hx : ∀ j, 0 ≤ x j) (hu : ∀ j, x j ≤ M) (r : ℕ) :
      (r:ℝ)*(∑ j, x j) ≤ (∑ j, (dis i j:ℝ)*x j) + (r:ℝ)^2*M := by
    have h : ∀ k : ℕ, (k:ℝ)*(∑ j, x j) ≤
        (∑ j, (min (dis i j) k:ℕ)*x j) + (k:ℝ)^2*M := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e (j : Fin n) :
            (min (dis i j) k:ℕ)*x j + x j =
            (min (dis i j) (k+1):ℕ)*x j + (if dis i j ≤ k then x j else 0) := by
          split
          · rename_i hp
            rw [min_eq_left hp,min_eq_left (Nat.le_succ_of_le hp)]
          · rename_i hp
            rw [min_eq_right (by omega : k ≤ dis i j),min_eq_right (by omega : k+1 ≤ dis i j)]
            push_cast
            ring
        have t := sum_congr (s₁:=univ) rfl (fun j _ => e j)
        rw [sum_add_distrib,sum_add_distrib,← sum_filter] at t
        have c : (∑ j ∈ univ.filter (fun j : Fin n => dis i j ≤ k), x j) ≤ (2*(k:ℝ)+1)*M := by
          apply le_trans (sum_le_sum (fun j _ => hu j))
          rw [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hm
          exact_mod_cast radius i k
        rw [Nat.cast_succ]
        linarith only [ih,t,c]
    apply le_trans (h r)
    exact add_le_add_left (sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left (dis i j) r) (hx j))) _

  have distance_floor (i : Fin n) :
      (n:ℝ)^2-1 ≤ 4 * ∑ j, (dis i j:ℝ) := by
    have h := radial i (fun _ => 1) 1 zero_le_one (fun _ => zero_le_one)
      (fun _ => le_rfl) (n/2)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    let k : ℝ := ↑(n/2)
    have h₀ : (n:ℝ)-2*k ≥ 0 := by
      have a : 2*(n/2) ≤ n := by omega
      exact sub_nonneg.mpr (by unfold k; exact_mod_cast a)
    have h₁ : (n:ℝ)-2*k ≤ 1 := by
      have a : n ≤ 1+2*(n/2) := by omega
      exact sub_le_iff_le_add.mpr (by unfold k; exact_mod_cast a)
    have hh := mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 1+((n:ℝ)-2*k) by linarith)
    unfold k at hh
    linarith only [h,hh]

  have reflect (hn : 3 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n) : ∀ j, x j.rev = x j := by
    have row (i : Fin n) : x i.rev*(∑ j : Fin n, (dis i j:ℝ)*x j.rev) = n := by
      rw [←hr i.rev]
      congr 1
      apply sum_nbij Fin.rev
      · exact fun _ _ => mem_univ _
      · intro j _ k _ e
        simpa using congrArg Fin.rev e
      · refine fun j _ => ⟨j.rev,mem_univ _,by simp⟩
      · intro j _
        have e : dis i j = dis i.rev j.rev := by
          simp only [dis, Fin.val_rev]
          omega
        rw [e]
    obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i : Fin n => x i / x i.rev)
      ⟨⟨0,by omega⟩,mem_univ _⟩
    have cmp (j : Fin n) : x a.rev*x j.rev ≤ x a*x j := by
      have t := ha j.rev (mem_univ _)
      simp only [Fin.rev_rev] at t
      rw [mul_comm]
      exact (div_le_div_iff₀ (hx _) (hx _)).mp t
    have eq (j : Fin n) (ne : j ≠ a) : x a.rev*x j.rev = x a*x j := by
      have t := row a
      rw [←hr a,mul_sum,mul_sum] at t
      have same := (sum_eq_sum_iff_of_le (s:=univ)
        (f:=fun k => x a.rev*((dis a k:ℝ)*x k.rev))
        (g:=fun k => x a*((dis a k:ℝ)*x k))
        (fun k _ => by
          linarith only [mul_le_mul_of_nonneg_right (cmp k) (Nat.cast_nonneg (α:=ℝ) (dis a k))])).mp t
      have pos : 0 < (dis a j:ℝ) := by
        have : j.val ≠ a.val := fun e => ne (Fin.ext e)
        exact_mod_cast (show 0 < dis a j by unfold dis;omega)
      apply mul_left_cancel₀ pos.ne'
      linarith only [same j (mem_univ _)]
    obtain ⟨k,hk,hk'⟩ : ∃ k : Fin n, k ≠ a ∧ k.rev ≠ a := by
      by_cases h : a.val=0 ∨ a.val=n-1
      · refine ⟨⟨1,by omega⟩,?_,?_⟩ <;> intro e <;> have l := congrArg Fin.val e <;>
          simp only [Fin.val_rev] at l <;> omega
      · refine ⟨⟨0,by omega⟩,?_,?_⟩ <;> intro e <;> have l := congrArg Fin.val e <;>
          simp only [Fin.val_rev] at l <;> omega
    have rev := eq k.rev hk'
    rw [Fin.rev_rev] at rev
    have fixed : x a.rev = x a := by
      apply mul_right_cancel₀ (add_pos (hx k) (hx k.rev)).ne'
      linarith only [eq k hk,rev]
    intro j
    by_cases e : j = a
    · rw [e,fixed]
    · have l := eq j e
      rw [fixed] at l
      exact mul_left_cancel₀ (hx a).ne' l

  have point_floor (hn : 3 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n) (i : Fin n) :
      2*(n:ℝ) ≤ (n-1:ℝ)*((∑ j, x j)*x i) := by
    have aux : (∑ j, (dis i j:ℝ)*x j) = ∑ j, (dis i j.rev:ℝ)*x j := by
      symm
      apply sum_nbij Fin.rev
      · exact fun _ _ => mem_univ _
      · intro j _ k _ e
        simpa using congrArg Fin.rev e
      · refine fun j _ => ⟨j.rev,mem_univ _,by simp⟩
      · intro j _
        rw [reflect hn x hx hr j]
    have b : (∑ j, (dis i j:ℝ)*x j)+(∑ j, (dis i j.rev:ℝ)*x j) ≤
        ((n:ℝ)-1)*∑ j, x j := by
      rw [←sum_add_distrib,mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [←add_mul]
      apply mul_le_mul_of_nonneg_right _ (hx j).le
      rw [le_sub_iff_add_le]
      exact_mod_cast (show dis i j+dis i j.rev+1 ≤ n by simp only [dis,Fin.val_rev];omega)
    rw [←aux] at b
    linarith only [hr i,mul_le_mul_of_nonneg_left b (hx i).le]

  have smooth (i : Fin n) (x : Fin n → ℝ) (M : ℝ) (hm : 0 ≤ M)
      (hx : ∀ j, 0 ≤ x j) (hu : ∀ j, x j ≤ M) (t : ℝ) (k : ℕ)
      (l : (k:ℝ) ≤ t) (r : t ≤ k+1) :
      t*(∑ j, x j) ≤ (∑ j, (dis i j:ℝ)*x j) + (t^2+1/4)*M := by
    have a := radial i x M hm hx hu k
    have b := radial i x M hm hx hu (k+1)
    rw [Nat.cast_succ] at b
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr r),
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr l),
      mul_nonneg (sq_nonneg (t-k-1/2)) hm]

  have radiusAt (a : Fin n) (x : Fin n → ℝ) (s : ℝ) (_hx : ∀ i, 0 < x i)
      (ha : ∀ j, x j ≤ x a) (hs : s = ∑ j, x j) (sp : 0 < s)
      (lo : ∀ j, 2 ≤ s*x j)
      (z : x a*(∑ j, (dis a j:ℝ)*x j) = (n:ℝ))
      (t : ℝ) (k : ℕ) (l : (k:ℝ) ≤ t*n) (r : t*n ≤ k+1) :
      t*(x a*s)^2 + ((n:ℝ)*(x a)^2)*(0.5-2*t-t^2*(x a*s-2)) ≤
        x a*s + (x a)^2/n * ((x a*s-2)/4+0.5) := by
    have np : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
    have q := smooth a (fun j => s*x j-2) (s*x a-2) (sub_nonneg.mpr (lo a))
      (fun j => sub_nonneg.mpr (lo j))
      (fun j => sub_le_sub (mul_le_mul_of_nonneg_left (ha j) sp.le) le_rfl) (t*n) k l r
    have eq : (∑ j, (dis a j:ℝ)*(s*x j-2)) =
        s*(∑ j, (dis a j:ℝ)*x j)-2*(∑ j, (dis a j:ℝ)) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [eq,sum_sub_distrib,← mul_sum,←hs] at q
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q
    apply le_of_mul_le_mul_right _ np
    have hdiv : (x a)^2/(n:ℝ)*((x a*s-2)/4+0.5)*n = (x a)^2*((x a*s-2)/4+0.5) := by
      rw [mul_right_comm,div_mul_cancel₀ _ np.ne']
    rw [add_mul (x a*s) _ (n:ℝ),hdiv]
    linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg (x a)),
      mul_le_mul_of_nonneg_left (distance_floor a) (sq_nonneg (x a)),
      congrArg (fun w => x a*s*w) z]

  have scalar (u p N : ℝ) (hn : 61 ≤ N) (hu : 2 ≤ u) (hp : 0 < p)
      (a : p*(N-1) ≤ 2*u*N)
      (b : u/5 ≤ 1 + (1/25+1/(4*N^2))*p)
      (g : (1/9:ℝ)*u^2 + p*(0.5-2*(1/9)-(1/9)^2*(u-2)) ≤ u + p/N^2 * ((u-2)/4+0.5))
      (j : (1/5:ℝ)*u^2 + p*(0.5-2*(1/5)-(1/5)^2*(u-2)) ≤ u + p/N^2 * ((u-2)/4+0.5)) :
      p ≤ 9.3 ∧ u ≤ 5.4 := by
    have nq : 3721 ≤ N^2 := by linarith only [sq_nonneg (N-61),hn]
    have p0 : p ≤ 2.1*u := by
      apply le_of_mul_le_mul_right _ (show 0 < N-1 by linarith)
      linarith only [a,mul_le_mul_of_nonneg_right hn (show 0 ≤ u by linarith),hu]
    have d : 1/(4*N^2) ≤ 0.000068 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have u0 : u ≤ 9 := by linarith only [p0,b,mul_le_mul_of_nonneg_right d hp.le]
    have error : p/N^2 * ((u-2)/4+0.5) ≤ 0.00061*p := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
      linarith only [mul_le_mul_of_nonneg_left u0 hp.le,mul_le_mul_of_nonneg_left nq hp.le,hp]
    have pk : p ≤ 9.3 := by
      by_contra! bad
      have s := mul_le_mul_of_nonneg_right bad.le
        (show 0 ≤ 0.5-2*(1/9:ℝ)-(1/9:ℝ)^2*(u-2)-0.00061 by linarith)
      linarith only [g,error,s,sq_nonneg (u-301/60)]
    refine ⟨pk,?_⟩
    by_contra! bad
    have s := mul_le_mul_of_nonneg_right pk
      (show 0 ≤ -(0.5-2*(1/5:ℝ)-(1/5:ℝ)^2*(u-2)-0.00061) by linarith)
    linarith only [j,error,s,bad,sq_nonneg (u-5.4)]

  have caps (hn : 61 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (a : Fin n) (ha : ∀ j, x j ≤ x a) :
      (n:ℝ)*x a^2 ≤ 9.3 ∧ x a*(∑ j, x j) ≤ 5.4 ∧ (∀ j, x a ≤ 2.7*x j) ∧ (n:ℝ)-1 ≤ 2*∑ j, x j/x a := by
    let s := ∑ j, x j
    have N : (61:ℝ) ≤ n := by exact_mod_cast hn
    have np : 0 < (n:ℝ) := by linarith
    have sp : 0 < s := sum_pos (fun j _ => hx j) ⟨a,mem_univ _⟩
    have lo (i : Fin n) : 2 ≤ s*x i := by
      apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)-1 by linarith)
      unfold s
      linarith only [point_floor (by omega) x hx hr i]
    have a1 : (x a)^2*((n:ℝ)-1) ≤ 2*(x a*s) := by
      have l : 2*(∑ j, (dis a j:ℝ)) ≤ s*(∑ j, (dis a j:ℝ)*x j) := by
        rw [mul_sum,mul_sum]
        exact sum_le_sum fun j _ => by
          linarith only [mul_le_mul_of_nonneg_left (lo j) (Nat.cast_nonneg (α:=ℝ) (dis a j))]
      have w : (x a)*((n:ℝ)-1) ≤ 2*s := by
        apply le_of_mul_le_mul_left _ np
        have h : (n:ℝ)*((n:ℝ)-1) ≤ 2*(s*(∑ j, (dis a j:ℝ)*x j)) := by
          linarith only [l,distance_floor a,N]
        linarith only [mul_le_mul_of_nonneg_left h (hx a).le,congrArg (s * ·) (hr a)]
      linarith only [mul_le_mul_of_nonneg_left w (hx a).le]
    have l (d : ℕ) (hd : 0 < d) : (↑(n/d):ℝ) ≤ (1/(d:ℝ))*n ∧
        (1/(d:ℝ))*n ≤ (↑(n/d):ℝ)+1 := by
      have pd : (0:ℝ) < d := by exact_mod_cast hd
      rw [one_div,inv_mul_eq_div,le_div_iff₀ pd,div_le_iff₀ pd]
      exact ⟨by exact_mod_cast Nat.div_mul_le_self n d,
        by exact_mod_cast (show n ≤ (n/d+1)*d by
          rw [Nat.add_mul,one_mul,Nat.mul_comm (n/d)]
          have := Nat.mod_add_div n d
          have := Nat.mod_lt n hd
          omega)⟩
    have l5 := l 5 (by decide)
    have l9 := l 9 (by decide)
    norm_num only [Nat.cast_ofNat] at l5 l9
    have q := smooth a x (x a) (hx a).le (fun i => (hx i).le) ha _ _ l5.1 l5.2
    have b : x a*s/5 ≤ 1 + (1/25+1/(4*(n:ℝ)^2))*(n*x a^2) := by
      have e : (1/25+1/(4*(n:ℝ)^2))*(n*x a^2)*n = ((1/5*(n:ℝ))^2+1/4)*x a^2 := by
        field_simp
        ring
      apply le_of_mul_le_mul_right _ np
      rw [add_mul 1,e]
      unfold s
      linarith only [mul_le_mul_of_nonneg_left q (hx a).le,hr a]
    have g := radiusAt a x s hx ha rfl sp lo (hr a) _ _ l9.1 l9.2
    have j := radiusAt a x s hx ha rfl sp lo (hr a) _ _ l5.1 l5.2
    have ei : (n:ℝ)*x a^2/(n:ℝ)^2 = x a^2/(n:ℝ) := by field_simp
    have h := scalar (x a*s) (n*x a^2) n N (by rw [mul_comm];exact lo a)
      (mul_pos np (pow_pos (hx a) _))
      (by linarith only [mul_le_mul_of_nonneg_left a1 np.le]) b
      (by rw [ei]; exact g) (by rw [ei]; exact j)
    refine ⟨h.1,h.2,fun i => ?_,?_⟩
    · apply le_of_mul_le_mul_left _ sp
      linarith only [h.2,lo i]
    · simp only [div_eq_mul_inv,←sum_mul]
      rw [←mul_assoc,←div_eq_mul_inv,le_div_iff₀ (hx a)]
      apply le_of_mul_le_mul_left _ (hx a)
      unfold s at a1
      linarith only [a1]
  exact ⟨shape, reflect, caps⟩

/- An explicit Gram representation of all positive integral entrywise powers. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
lemma gram (n : ℕ) :
  let dis (i j : Fin n) : ℕ := ((i.val:ℤ)-j.val).natAbs
  let Positive (B : Fin n → Fin n → ℝ) :=
    ∀ z : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, B i j * (z i * z j)
  (∀ (x : Fin n → ℝ) (_hn : 0 < n) (_hx : ∀ i, 0 < x i)
    (_hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
    (k : ℕ),
    Positive (fun i j => (1-x i*x j*(dis i j:ℝ))^k)) := by
  intro dis Positive


  have powers (B : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (v : Fin n → ℕ → ℝ)
      (rep : ∀ i j, B i j = b i*b j+2*(∑ k ∈ range n, v i k*v j k))
      (k : ℕ) : Positive (fun i j => B i j^k) := by
    induction k with
    | zero =>
      intro z
      simp only [pow_zero,one_mul,←mul_sum,←sum_mul]
      exact mul_self_nonneg _
    | succ k ih =>
      intro z
      let F (a : Fin n → ℝ) (i j : Fin n) := B i j ^ k * ((a i*z i)*(a j*z j))
      have p (i j : Fin n) : B i j^(k+1)*(z i*z j) =
          F b i j + 2*∑ l ∈ range n, F (fun h => v h l) i j := by
        unfold F
        rw [pow_succ]
        conv_lhs => arg 1; arg 2; rw [rep]
        simp only [mul_add,add_mul,mul_sum,sum_mul]
        congr 1
        · ring
        · exact sum_congr rfl fun l _ => by ring
      have sh (T : Fin n → Fin n → ℕ → ℝ) :
          (∑ i, ∑ j, ∑ l ∈ range n, T i j l) = ∑ l ∈ range n, ∑ i, ∑ j, T i j l := by
        rw [sum_comm (s:=range n) (t:=univ) (f:=fun l i => ∑ j, T i j l)]
        exact sum_congr rfl fun i _ => sum_comm
      simp only [p,sum_add_distrib,←mul_sum]
      rw [sh]
      exact add_nonneg (ih (fun h => b h*z h))
        (mul_nonneg (by norm_num) (sum_nonneg (fun l _ => ih (fun h => v h l*z h))))

  have kernel (x : Fin n → ℝ) (i j : Fin n) :
      x i*x j*(dis i j:ℝ) = (i.val:ℝ)*x i*x j+x i*((j.val:ℝ)*x j)-
        2*(∑ k ∈ range n, (if k < i.val then x i else 0)*(if k < j.val then x j else 0)) := by
    have e : (∑ k ∈ range n, (if k < i.val then x i else 0)*(if k < j.val then x j else 0)) =
        (min i.val j.val : ℕ)*(x i*x j) := by
      have t (k : ℕ) : (if k < i.val then x i else 0)*(if k < j.val then x j else 0) =
          (if k < min i.val j.val then x i*x j else 0) := by
        split_ifs <;> first | ring1 | exfalso;omega
      have r : (range n).filter (fun k => k < min i.val j.val) = range (min i.val j.val) := by
        ext k
        simp only [mem_filter,mem_range]
        omega
      simp_rw [t]
      rw [←sum_filter,r,sum_const,card_range,nsmul_eq_mul]
    rw [e]
    have h : (dis i j:ℝ)+2*(min i.val j.val:ℕ) = i.val+(j.val:ℝ) := by
      exact_mod_cast (show dis i j+2*min i.val j.val = i.val+j.val by unfold dis;omega)
    linarith only [congrArg (fun z => z*x i*x j) h]

  have gram_formula (x a : Fin n → ℝ) (v : Fin n → ℕ → ℝ)
      (rows : ∀ i, (∑ j, (a i*x j+x i*a j-2*(∑ k ∈ range n, v i k*v j k))) = (n:ℝ))
      (i j : Fin n) :
      let s := ∑ h, x h
      let b := fun k => ∑ h, v h k
      s^2 * (1-(a i*x j+x i*a j-2*(∑ k ∈ range n, v i k*v j k))) =
      (s-n*x i)*(s-n*x j)+2*(∑ k ∈ range n, (s*v i k-x i*b k)*(s*v j k-x j*b k)) := by
    intro s b
    have mc (u : Fin n) :
        a u*s+x u*(∑ h, a h)-2*(∑ k ∈ range n, v u k*b k) = (n:ℝ) := by
      have p := rows u
      simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at p
      rw [sum_comm (s:=univ) (t:=range n)] at p
      simp only [←mul_sum] at p
      exact p
    have ma : (∑ h,a h)*s+s*(∑ h,a h)-2*(∑ k ∈ range n, (b k)^2) = (n:ℝ)^2 := by
      have t := sum_congr (s₁:=univ) rfl (fun u _ => mc u)
      simp only [sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
      rw [sum_comm (s:=univ) (t:=range n)] at t
      simp only [←sum_mul] at t
      simp only [b,s,pow_two] at t ⊢
      exact t
    have g : (∑ k ∈ range n, (s*v i k-x i*b k)*(s*v j k-x j*b k)) =
        s^2*(∑ k ∈ range n, v i k*v j k) - s*x j*(∑ k ∈ range n, v i k*b k)
        - s*x i*(∑ k ∈ range n, v j k*b k) + x i*x j*(∑ k ∈ range n, (b k)^2) := by
      simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [g]
    linarith only [congrArg (fun w => s*x j*w) (mc i),congrArg (fun w => s*x i*w) (mc j),
      congrArg (fun w => x i*x j*w) ma]

  have distance_powers (x : Fin n → ℝ) (hn : 0 < n) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (k : ℕ) :
      Positive (fun i j => (1-x i*x j*(dis i j:ℝ))^k) := by
    let a := fun i : Fin n => (i.val:ℝ)*x i
    let v := fun (i : Fin n) (l : ℕ) => if l < i.val then x i else 0
    let s := ∑ j, x j
    let b := fun l => ∑ j, v j l
    have hs : 0 < s := by
      have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      exact sum_pos (fun i _ => hx i) univ_nonempty
    have rows : ∀ i, (∑ j, (a i*x j+x i*a j-2*(∑ l ∈ range n, v i l*v j l))) = (n:ℝ) := by
      intro i
      rw [←hr i,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      exact (kernel x i j).symm.trans (by ring)
    let B := fun i j => s^2*(1-x i*x j*(dis i j:ℝ))
    have rep : ∀ i j, B i j = (s-n*x i)*(s-n*x j)+
        2*(∑ l ∈ range n, (s*v i l-x i*b l)*(s*v j l-x j*b l)) := by
      intro i j
      dsimp only [B]
      rw [kernel]
      exact gram_formula x a v rows i j
    intro z
    have h := powers B (fun i => s-n*x i) (fun i l => s*v i l-x i*b l) rep k z
    apply nonneg_of_mul_nonneg_right _ (show 0 < (s^2)^k by positivity)
    simp only [B,mul_pow,mul_assoc] at h
    simp only [mul_sum,mul_assoc]
    exact h
  exact distance_powers

/- Stability under diagonal rescaling via weighted ranks, including ties. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
lemma rankBound (n : ℕ) :
  let dis (i j : Fin n) : ℕ := ((i.val:ℤ)-j.val).natAbs
  let rows (A : (Fin n → Fin n → ℝ)) := ∑ i, |∑ j, A i j|
  let mass (A : (Fin n → Fin n → ℝ)) := ∑ i, ∑ j, |A i j|
  let _unit (g : ℕ → ℕ) (n : ℕ) :=
    g 0 = 0 ∧ ∀ a b : ℕ, a < n → b < n → g a = g b → a = b
  let weighted (x : Fin n → ℝ) (f : ℕ → ℕ) : (Fin n → Fin n → ℝ) :=
    fun i j => x i*x j * f (dis i j)
  let step (a b : ℝ) : ℝ := if a < b then 1 else if b < a then 0 else 1/2
  let _rank (w z : Fin n → ℝ) (P : Finset (Fin n)) (i : Fin n) :=
    ∑ j ∈ P, w j * step (z j) (z i)
  let _potential (t : ℝ) := if t ≤ 2 then 0 else t^3-4*t
  (∀ (_hn : 57 ≤ n) (f : ℕ → ℕ) (_h0 : f 0 = 0)
    (_hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
    (x y : Fin n → ℝ) (_hx : ∀ i, 0 < x i) (_hy : ∀ i, 0 < y i)
    (a : Fin n) (_ha : ∀ j, x j ≤ x a) (_low : (n:ℝ)-1 ≤ 2*∑ j, x j/x a),
    mass (fun i j => weighted y f i j-weighted x f i j) ≤
      12*rows (fun i j => weighted y f i j-weighted x f i j)) ∧
    (∀ (i j : Fin n),
    dis i j = dis j i) := by
  intro dis rows mass unit weighted step rank potential
  have stepExpr (a b : ℝ) : step a b = if a < b then 1 else if b < a then 0 else 1/2 := rfl
  have rankExpr (w z : Fin n → ℝ) (P : Finset (Fin n)) (i : Fin n) : rank w z P i = ∑ j ∈ P, w j * step (z j) (z i) := rfl
  have potentialExpr (t : ℝ) : potential t = if t ≤ 2 then 0 else t^3-4*t := rfl

  have distance_lt (i j : Fin n) : dis i j < n := by unfold dis; omega

  have distance_symm (i j : Fin n) : dis i j = dis j i := by unfold dis; omega

  have num (g : ℕ → ℕ) (hg : unit g n) (P : Finset (Fin n)) (i : Fin n) (r : ℕ) :
      (P.filter (fun j => g (dis i j) ≤ r)).card ≤ 2*r+1 := by
    let enc (j : Fin n) := if i.val ≤ j.val then r + g (dis i j) else r - g (dis i j)
    rw [←card_range (2*r+1)]
    refine card_le_card_of_injOn enc ?_ ?_
    · intro j hj
      have u := (mem_filter.mp hj).2
      apply mem_range.mpr
      dsimp only [enc]
      split <;> omega
    · intro j hj k hk eq
      have u := (mem_filter.mp hj).2
      have v := (mem_filter.mp hk).2
      have z : g (dis i j) = g (dis i k) := by
        unfold enc at eq
        split_ifs at eq <;> omega
      have e := hg.2 _ _ (distance_lt i j) (distance_lt i k) z
      have ne : g (dis i j) = 0 → dis i j = 0 :=
        fun h => hg.2 _ _ (distance_lt i j) (Nat.zero_lt_of_lt i.isLt) (h.trans hg.1.symm)
      apply Fin.ext
      unfold enc at eq
      unfold dis at eq e ne z u v
      split_ifs at eq <;> omega

  have units (f : ℕ → ℕ) (h0 : f 0 = 0) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
      unit f n ∧ unit (fun d => if d = 0 then 0 else n-f d) n := by
    have h (a : ℕ) (e : a < n) : f a < n ∧ (a ≠ 0 → 0 < f a) := by
      by_cases ha : a = 0
      · subst a; simp [h0,e]
      have t := hf.mapsTo (show a ∈ Set.Ico 1 n from ⟨by omega,e⟩)
      exact ⟨t.2,fun _ => t.1⟩
    have inj (a b : ℕ) (ha : a < n) (hb : b < n) (eq : f a = f b) : a = b := by
      by_cases ea : a = 0
      · have := h b hb
        rw [ea,h0] at eq
        omega
      by_cases eb : b = 0
      · have := h a ha
        rw [eb,h0] at eq
        omega
      exact hf.injOn (show a ∈ Set.Ico 1 n from ⟨by omega,ha⟩) ⟨by omega,hb⟩ eq
    refine ⟨⟨h0,inj⟩,by simp,?_⟩
    intro a b ha hb eq
    have e := h a ha
    have l := h b hb
    apply inj a b ha hb
    dsimp only at eq
    split_ifs at eq <;> first | omega | subst_vars; rfl

  have stepSum (a b : ℝ) : step a b + step b a = 1 := by
    unfold step
    split_ifs <;> linarith

  have bounds (a b : ℝ) : 0 ≤ step a b ∧ step a b ≤ 1 := by
    unfold step
    split_ifs <;> constructor <;> norm_num

  have mono (w z : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j)
      (P : Finset (Fin n)) (i j : Fin n) (h : z i ≤ z j) :
      rank w z P i ≤ rank w z P j := by
    apply sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (hw _)
    unfold step
    split_ifs <;> linarith

  have sq (w z : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j)
      (P Q : Finset (Fin n)) (sub : Q ⊆ P) :
      (∑ j ∈ Q, w j)^2 ≤ 2*∑ j ∈ Q, w j * rank w z P j := by
    let a := fun i j => w i*(w j*step (z j) (z i))
    have swap : (∑ i ∈ Q, ∑ j ∈ Q, a j i) = (∑ i ∈ Q, ∑ j ∈ Q, a i j) := sum_comm
    have eq (i j) : w i*w j = a i j + a j i := by
      unfold a
      linarith only [congrArg (fun t => w i*w j*t) (stepSum (z j) (z i))]
    have pair : (∑ j ∈ Q, w j)^2 = 2 * (∑ i ∈ Q, ∑ j ∈ Q, a i j) := by
      rw [pow_two,sum_mul]
      simp only [mul_sum]
      have r := sum_congr (s₁:=Q) rfl fun i _ => sum_congr (s₁:=Q) rfl fun j _ => eq i j
      rw [show (∑ i ∈ Q, ∑ j ∈ Q, w i*w j) = _ from r]
      simp only [sum_add_distrib,swap,two_mul]
    rw [pair]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine sum_le_sum fun i _ => ?_
    rw [rankExpr,mul_sum]
    exact sum_le_sum_of_subset_of_nonneg sub (fun j _ _ =>
      mul_nonneg (hw i) (mul_nonneg (hw j) (bounds _ _).1))

  have telescope (t v : ℝ) (h : t-1 ≤ v) :
      potential t - potential (t-2) ≤ 6*v^2 := by
    unfold potential
    split
    · rename_i e
      rw [if_pos (by linarith)]
      linarith only [sq_nonneg v]
    · rename_i e
      have u := sq_le_sq' (by linarith : -v ≤ t-1) h
      split
      · rename_i k
        have r : (t-2)^3 ≤ 4*(t-2) := by
          have q := sq_le_sq' (by linarith : -(2:ℝ) ≤ t-2) k
          linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ t-2 by linarith)]
        linarith only [r,u]
      · linarith only [u]

  have tailRank (w z : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, w j ≤ 1)
      (P : Finset (Fin n)) (g : Fin n → ℕ) (ub : ∀ j, g j ≤ n)
      (cnt : ∀ r, (P.filter (fun j => g j ≤ r)).card ≤ 2*r+1) (a : ℝ)
      (ac : 0 ≤ a) :
      potential ((∑ j ∈ P, w j)-a) ≤
        12*(∑ j ∈ P, (w j*(rank w z P j-a)) * (g j:ℝ)) + 6*n*a^2 := by
    let s := ∑ j ∈ P, w j
    let d := fun j => w j*(rank w z P j-a)
    let F (r : ℕ) := potential (s-a-2*r)
    let partialSum (r : ℕ) := ∑ j ∈ P, d j * (min (g j) r:ℕ)
    have cost (r : ℕ) : F r - F (r+1) ≤ 12*(partialSum (r+1)-partialSum r) + 6*a^2 := by
      let Q := P.filter (fun j => ¬ g j ≤ r)
      have b : (∑ j ∈ P.filter (fun j => g j ≤ r), w j) ≤ 2*(r:ℝ)+1 := by
        refine (sum_le_sum fun j _ => hu j).trans ?_
        simp only [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast cnt r
      have h : s-a-2*r-1 ≤ (∑ j ∈ Q, w j)-a := by
        have e := sum_filter_add_sum_filter_not P (fun j => g j ≤ r) w
        dsimp only [Q,s]
        linarith only [b,e]
      have e : partialSum (r+1)-partialSum r = ∑ j ∈ Q, d j := by
        unfold partialSum Q
        rw [sum_filter,←sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        split
        · rename_i h
          rw [min_eq_right (by omega : r+1 ≤ g j),min_eq_right (by omega : r ≤ g j)]
          push_cast; ring
        · rename_i h
          rw [min_eq_left (by omega : g j ≤ r+1),min_eq_left (by omega : g j ≤ r)]
          ring
      rw [e]
      dsimp only [F,d]
      simp only [mul_sub,sum_sub_distrib,←sum_mul,Nat.cast_succ,
        show s-a-2*((r:ℝ)+1) = s-a-2*r-2 by ring]
      linarith only [telescope _ _ h,sq w z hw P Q (filter_subset _ _)]
    have t := sum_le_sum (s:=range n) fun i _ => cost i
    rw [sum_range_sub' F,sum_add_distrib,←mul_sum,sum_range_sub partialSum,sum_const,card_range] at t
    have fn : F n = 0 := by
      have h : s ≤ (n:ℝ) := by
        refine (sum_le_sum (s:=P) fun j _ => hu j).trans ?_
        simp only [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (show P.card ≤ n by simpa using card_le_univ P)
      exact if_pos (by linarith)
    have pn : partialSum n = ∑ j ∈ P, d j * (g j:ℝ) := by
      simp only [partialSum,min_eq_left (ub _)]
    have pz : partialSum 0 = 0 := by simp [partialSum]
    have fz : F 0 = potential (s-a) := by simp [F]
    rw [fn,pz,pn,fz,nsmul_eq_mul] at t
    dsimp only [s,d] at t
    linarith only [t]

  have charge (N T s a : ℝ) (big : 57 ≤ N) (low : N-1 ≤ 2*T)
      (lin : a = s/5 - T/40) (pa : 0 ≤ a) : 6*N*a^2 ≤ potential (s-a) := by
    let c := T/8
    have C : 3.5 ≤ c := by unfold c;linarith
    have eq : s-a = 4*a+c := by unfold c;linarith
    have l : 6*N ≤ 98*c := by unfold c;linarith
    rw [eq,potentialExpr,if_neg (by linarith)]
    have e : (4*a+c)^3 - 108*c*a^2 = (4*a-2*c)^2*(4*a+c/4) := by ring
    linarith only [e,mul_le_mul_of_nonneg_right l (sq_nonneg a),
      mul_le_mul_of_nonneg_left (show 3.5/4 ≤ 4*a+c/4 by linarith) (sq_nonneg (4*a-2*c)),
      mul_le_mul_of_nonneg_right C (sq_nonneg a),
      sq_nonneg (7*a-c-8/7), sq_nonneg (c-3.5), C]

  have ordered (P : Finset (Fin n)) (A B m : Fin n → ℝ) (hm : ∀ j, 0 ≤ m j)
      (hb : ∀ j ∈ P, 0 ≤ B j) (ha : 0 ≤ ∑ j ∈ P, m j*A j)
      (mon : ∀ i j, 0 ≤ (A i-A j)*(B i-B j)) :
      0 ≤ ∑ j ∈ P, m j*A j*B j := by
    by_cases h : ∀ i ∈ P, m i = 0
    · exact le_of_eq (sum_eq_zero fun i hi => by simp [h i hi]).symm
    push Not at h
    obtain ⟨i,hi,pi⟩ := h
    have hp := sum_pos' (s:=P) (fun i _ => hm i) ⟨i,hi,lt_of_le_of_ne (hm i) (Ne.symm pi)⟩
    have p (j k : Fin n) : m j*A j*(m k*B k)+m j*B j*(m k*A k) ≤
        m j*A j*B j*m k + m j*(m k*A k*B k) := by
      linarith only [mul_nonneg (mul_nonneg (hm j) (hm k)) (mon j k)]
    have e := sum_le_sum (s:=P) fun j _ => sum_le_sum (s:=P) fun k _ => p j k
    simp only [sum_add_distrib,←mul_sum,←sum_mul] at e
    apply le_of_mul_le_mul_right _ hp
    rw [zero_mul]
    linarith only [e,mul_nonneg ha (sum_nonneg fun i hi => mul_nonneg (hm i) (hb i hi))]

  have half (w z e : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, w j ≤ 1)
      (hn : 57 ≤ n) (low : (n:ℝ)-1 ≤ 2*∑ j, w j)
      (P : Finset (Fin n)) (g : Fin n → ℕ) (ub : ∀ j, g j ≤ n)
      (cnt : ∀ r, (P.filter (fun j => g j ≤ r)).card ≤ 2*r+1)
      (he : ∀ j ∈ P, 0 ≤ e j) (he' : ∀ i j, z i ≤ z j → e i ≤ e j) :
      ((∑ j ∈ P, w j)/5-(∑ j, w j)/40)*(∑ j ∈ P, w j*g j*e j) ≤
        ∑ j ∈ P, rank w z P j*(w j*g j*e j) := by
    let a := (∑ j ∈ P, w j)/5-(∑ j, w j)/40
    let m (j : Fin n) := w j*(g j:ℝ)
    let u (j : Fin n) := rank w z P j-a
    have hn' : (57:ℝ) ≤ n := by exact_mod_cast hn
    have mp (j : Fin n) : 0 ≤ m j := mul_nonneg (hw j) (Nat.cast_nonneg _)
    have p : 0 ≤ ∑ j ∈ P, m j*u j := by
      by_cases ac : 0 ≤ a
      · have k := (charge n (∑ j, w j) (∑ j ∈ P, w j) a hn' low rfl ac).trans (tailRank w z hw hu P g ub cnt a ac)
        have r : (∑ j ∈ P, m j*u j) = ∑ j ∈ P, (w j*(rank w z P j-a))*(g j:ℝ) :=
          sum_congr rfl fun j _ => by dsimp only [m,u];ring
        rw [r]
        linarith only [k]
      · exact sum_nonneg fun j _ => mul_nonneg (mp j)
          (sub_nonneg.mpr ((le_of_not_ge ac).trans (sum_nonneg fun k _ => mul_nonneg (hw k) (bounds _ _).1)))
    have t := ordered P u e m mp he p (by
      intro i j
      rcases le_total (z i) (z j) with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (sub_le_sub (mono w z hw P i j h) (le_refl a)))
          (sub_nonpos.mpr (he' i j h))
      · exact mul_nonneg (sub_nonneg.mpr (sub_le_sub (mono w z hw P j i h) (le_refl a)))
          (sub_nonneg.mpr (he' j i h)))
    rw [←sub_nonneg,mul_sum,←sum_sub_distrib]
    apply le_trans t
    refine sum_le_sum fun j _ => le_of_eq ?_
    dsimp only [m,u,a]
    ring

  have high (w z e : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, w j ≤ 1)
      (hn : 57 ≤ n) (low : (n:ℝ)-1 ≤ 2*∑ j, w j)
      (P : Finset (Fin n)) (g : Fin n → ℕ) (ub : ∀ j, g j ≤ n)
      (cnt : ∀ r, (P.filter (fun j => g j ≤ r)).card ≤ 2*r+1)
      (he : ∀ j ∈ P, 0 ≤ e j) (he' : ∀ i j, z i ≤ z j → e i ≤ e j)
      (cut : ∀ j ∈ P, ∀ k ∈ Pᶜ, z k < z j) :
      (0.8*(∑ j ∈ Pᶜ, w j)+0.175*(∑ j, w j))*(∑ j ∈ P, w j*g j*e j) ≤
        ∑ j ∈ P, rank w z univ j*(w j*g j*e j) := by
    have h := half w z e hw hu hn low P g ub cnt he he'
    have c (j) (hj : j ∈ P) : rank w z univ j = rank w z P j + ∑ k ∈ Pᶜ, w k := by
      unfold rank
      rw [←sum_add_sum_compl P]
      congr 1
      exact sum_congr rfl fun k hk => by rw [stepExpr,if_pos (cut j hj k hk),mul_one]
    have t : 0.8*(∑ j ∈ Pᶜ, w j)+0.175*(∑ j, w j) =
        ((∑ j ∈ P, w j)/5-(∑ j, w j)/40) + ∑ j ∈ Pᶜ, w j := by
      linarith only [sum_add_sum_compl P w]
    rw [t,add_mul]
    apply (add_le_add h (le_refl _)).trans_eq
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [c j hj,add_mul]

  have duality (w z e : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, w j ≤ 1)
      (hn : 57 ≤ n) (low : (n:ℝ)-1 ≤ 2*∑ j, w j)
      (g : Fin n → ℕ) (ub : ∀ j, g j ≤ n)
      (cnt : ∀ (P : Finset (Fin n)) r, (P.filter (fun j => g j ≤ r)).card ≤ 2*r+1)
      (ord : ∀ i j, z i ≤ z j → e i ≤ e j) (i : Fin n) :
      let T := ∑ j, w j
      let H := rank w z univ
      let E := fun j => w j*g j*e j
      0.075*T*(∑ j, |E j|) ≤ (∑ j, H j*E j)-H i*(∑ j, E j)+0.9*T*|∑ j, E j| := by
    intro T H E
    let P := univ.filter (fun j => 0 ≤ e j)
    let q := ∑ k ∈ Pᶜ, w k
    have a (j) (h : j ∈ P) : 0 ≤ e j := (mem_filter.mp h).2
    have b (j) (h : j ∈ Pᶜ) : e j < 0 :=
      lt_of_not_ge fun t => mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,t⟩)
    have sep (j) (hj : j ∈ P) (k) (hk : k ∈ Pᶜ) : z k < z j :=
      lt_of_not_ge fun h => (b k hk).not_ge ((a j hj).trans (ord j k h))
    have plus : (0.8*q+0.175*T)*(∑ j ∈ P, E j) ≤ ∑ j ∈ P, H j*E j :=
      high w z e hw hu hn low P g ub (cnt P) a ord sep
    have minus := high w (fun j => -z j) (fun j => -e j) hw hu hn low Pᶜ g ub (cnt Pᶜ)
      (fun j hj => neg_nonneg.mpr (b j hj).le)
      (fun j k h => neg_le_neg (ord k j (neg_le_neg_iff.mp h)))
      (by rw [compl_compl];exact fun j hj k hk => neg_lt_neg (sep k hk j hj))
    have rev (j) : rank w (fun k => -z k) univ j = T-H j := by
      rw [eq_sub_iff_add_eq]
      dsimp only [T,H,rank]
      rw [←sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [←mul_add]
      simp only [step,neg_lt_neg_iff]
      split_ifs <;> first | ring1 | linarith
    simp only [compl_compl,rev,mul_neg,sum_neg_distrib,sub_mul,sum_sub_distrib,←mul_sum] at minus
    have s : (∑ j ∈ P, w j) = T-q := eq_sub_iff_add_eq.mpr (sum_add_sum_compl P w)
    rw [s] at minus
    have neg : (0.8*q+0.025*T)*(∑ j ∈ Pᶜ, E j) ≤ ∑ j ∈ Pᶜ, H j*E j := by
      dsimp only [E]
      linarith only [minus]
    have absE : (∑ j, |E j|) = (∑ j ∈ P, E j) - ∑ j ∈ Pᶜ, E j := by
      rw [←sum_add_sum_compl P,sub_eq_add_neg,←sum_neg_distrib]
      congr 1
      · exact sum_congr rfl fun j hj =>
          abs_of_nonneg (mul_nonneg (mul_nonneg (hw j) (Nat.cast_nonneg _)) (a j hj))
      · exact sum_congr rfl fun j hj =>
          abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw j) (Nat.cast_nonneg _)) (b j hj).le)
    have hi : 0 ≤ H i := sum_nonneg fun j _ => mul_nonneg (hw j) (bounds _ _).1
    have ht : H i ≤ T := sum_le_sum fun j _ =>
      mul_le_of_le_one_right (hw j) (bounds _ _).2
    have q0 : 0 ≤ q := sum_nonneg fun j _ => hw j
    have q1 : q ≤ T := by linarith only [s,sum_nonneg (s:=P) (fun j _ => hw j)]
    have d : |H i-(0.8*q+0.1*T)| ≤ 0.9*T := abs_le.mpr ⟨by linarith,by linarith⟩
    have l : (H i-(0.8*q+0.1*T))*(∑ j,E j) ≤ 0.9*T*|∑ j,E j| := (le_abs_self ((H i-(0.8*q+0.1*T))*(∑ j,E j))).trans
      (by rw [abs_mul];exact mul_le_mul_of_nonneg_right d (abs_nonneg _))
    rw [←sum_add_sum_compl P E] at l
    rw [absE,←sum_add_sum_compl P E,←sum_add_sum_compl P (fun j => H j*E j)]
    linarith only [plus,neg,l]

  have stability (hn : 57 ≤ n) (f : ℕ → ℕ) (h0 : f 0 = 0)
      (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
      (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
      (a : Fin n) (ha : ∀ j, x j ≤ x a) (low : (n:ℝ)-1 ≤ 2*∑ j, x j/x a) :
      mass (fun i j => weighted y f i j-weighted x f i j) ≤
        12*rows (fun i j => weighted y f i j-weighted x f i j) := by
    let w := fun j => x j/x a
    let z := fun j => y j/x j
    let T := ∑ j, w j
    let H := rank w z univ
    let E := fun i j => weighted y f i j-weighted x f i j
    have wp (j) : 0 ≤ w j := (div_pos (hx j) (hx a)).le
    have wu (j) : w j ≤ 1 := (div_le_one (hx a)).mpr (ha j)
    have tp : 0 < T := sum_pos (s:=univ) (fun j _ => div_pos (hx j) (hx a)) ⟨a,mem_univ _⟩
    have symm (i j) : E i j = E j i := by
      dsimp only [E,weighted]
      rw [distance_symm i j,mul_comm (y i),mul_comm (x i)]
    have row (i : Fin n) :
        0.075*T*(∑ j, |E i j|) ≤
          (∑ j, H j*E i j)-H i*(∑ j, E i j)+0.9*T*|∑ j, E i j| := by
      let g := fun j => f (dis i j)
      let e := fun j => x i*x a*(z i*z j-1)
      have ub (j) : g j ≤ n := by
        by_cases b : dis i j = 0
        · simp [g,b,h0]
        exact (hf.mapsTo (show dis i j ∈ Set.Ico 1 n from ⟨by omega,distance_lt i j⟩)).2.le
      have inc (j k) (l : z j ≤ z k) : e j ≤ e k :=
        mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left l (div_pos (hy i) (hx i)).le)
          le_rfl) (mul_pos (hx i) (hx a)).le
      have eq : E i = fun j => w j*g j*e j := by
        funext j
        dsimp only [E,weighted,w,g,e,z]
        have p := hx i
        have q := hx j
        have r := hx a
        field_simp
      rw [eq]
      exact duality w z e wp wu hn low g ub (fun P r => num f (units f h0 hf).1 P i r) inc i
    have s : (∑ i, ∑ j, H j*E i j) = ∑ i, H i*(∑ j, E i j) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [symm]
    have t := sum_le_sum (s:=univ) fun i _ => row i
    rw [←mul_sum,sum_add_distrib,sum_sub_distrib,s,sub_self,zero_add,←mul_sum] at t
    change mass E ≤ 12*rows E
    unfold mass rows
    apply le_of_mul_le_mul_left _ tp
    linarith only [t]
  exact ⟨stability, distance_symm⟩

/- The discrete potential and weighted variation on either side of a peak. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
lemma transport (n : ℕ) :
  let dis (i j : Fin n) : ℕ := ((i.val:ℤ)-j.val).natAbs
  let pad (x : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then x ⟨j,h⟩ else 0
  let weighted (x : Fin n → ℝ) (f : ℕ → ℕ) : (Fin n → Fin n → ℝ) :=
    fun i j => x i*x j * f (dis i j)
  let rows (A : (Fin n → Fin n → ℝ)) := ∑ i, |∑ j, A i j|
  let energy (n : ℕ) (f : ℕ → ℕ) := ∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2
  let _bid (G : ℝ → ℝ) (x z : Fin n → ℝ) (d h : ℕ) :=
    ∑ i ∈ range n, pad z i * G (h * (pad x i * pad x (d+i)))
  let Control (G : ℝ → ℝ) (L : ℝ) := G 0 = 0 ∧ 0 ≤ L ∧
    ∀ h u v : ℝ, 0 ≤ h → 0 ≤ u → 0 ≤ v →
      |(G ((h+1)*u) - G (h*u)) - (G ((h+1)*v)-G (h*v))| ≤ L*|u-v|
  (∀ (_hn : 3 ≤ n) (x z : Fin n → ℝ) (_hx : ∀ i, 0 < x i) (_hz : ∀ i, |z i| ≤ 1)
    (_hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
    (a : Fin n) (_ha : ∀ j, x j ≤ x a) (_ratio : ∀ j, x a ≤ 2.7*x j)
    (G : ℝ → ℝ) (L : ℝ) (_gc : Control G L)
    (f : ℕ → ℕ) (_h : f 0 = 0) (_hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)),
    (∑ i, ∑ j, z i*G (weighted x f i j)) - (∑ i, ∑ j, z i*G (weighted x id i j)) ≤
      1.4315*L*x a^2*energy n f) ∧
    (∀ (_hn : 3 ≤ n) (x : Fin n → ℝ) (_hx : ∀ i, 0 < x i)
    (_hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
    (a : Fin n) (_ha : ∀ j, x j ≤ x a) (_ratio : ∀ j, x a ≤ 2.7*x j)
    (f : ℕ → ℕ) (_h : f 0 = 0) (_hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)),
    rows (fun i j => weighted x f i j-weighted x id i j) ≤ 1.4315*x a^2*energy n f) := by
  intro dis pad weighted rows energy bid Control
  have padExpr (x : Fin n → ℝ) (j : ℕ) : pad x j = if h : j < n then x ⟨j,h⟩ else 0 := rfl
  have weightedExpr (x : Fin n → ℝ) (f : ℕ → ℕ) (i j : Fin n) : weighted x f i j = x i*x j * f (dis i j) := rfl
  have distance_symm : ∀ (i j : Fin n),
      dis i j = dis j i := ((rankBound n).2)
  have shape : ∀ (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (a : Fin n) (ha : ∀ j, x j ≤ x a),
      ∀ k : ℕ, (k < a.val → pad x k ≤ pad x (k+1)) ∧
        (a.val ≤ k → pad x (k+1) ≤ pad x k) := ((geometry n).1)
  have reflect : ∀ (hn : 3 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n),
      ∀ j, x j.rev = x j := ((geometry n).2.1)
  have dual (B : ℕ → ℕ → ℝ) (k : ℝ)
      (h : ∀ i : ℕ, 1 ≤ i → i + 1 < n → ∀ t,
        |(B i (t+1)-B i t)-(B (i+1) (t+1)-B (i+1) t)| ≤ 2*k)
      (f : ℕ → ℕ) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
      (∑ d ∈ Ico 1 n, B d (f d)) - (∑ d ∈ Ico 1 n, B d d) ≤ k * energy n f := by
    let D (i t : ℕ) := B i (t+1)-B i t
    let P (j : ℕ) := ∑ t ∈ range j, (D t t - k)
    have sub (a b : ℕ) (ha : 1 ≤ a) (e : a ≤ b) (hb : b < n) (t : ℕ) :
        D a t - D b t ≤ 2*k*((b:ℝ)-a) := by
      induction b,e using Nat.le_induction with
      | base => simp
      | succ b ab ih =>
        have u : D b t-D (b+1) t ≤ 2*k := (le_abs_self _).trans (h b (by omega) hb t)
        push_cast
        linarith only [ih (by omega),u]
    have test (i j : ℕ) (hi : 1 ≤ i ∧ i < n) (hj : 1 ≤ j ∧ j < n) :
        B i j - B i i ≤ P j - P i + k*((j:ℝ)-i)^2 := by
      let R (t : ℕ) := P t - B i t + k*((t:ℝ)-i)^2
      have e (t : ℕ) : R (t+1)-R t = D t t - D i t + 2*k*((t:ℝ)-i) := by
        dsimp only [R,P,D]
        rw [sum_range_succ]
        push_cast
        ring
      have down (a b : ℕ) (ha : 1 ≤ a) (ab : a ≤ b) (ib : b ≤ i) : R b ≤ R a := by
        induction b,ab using Nat.le_induction with
        | base => exact le_rfl
        | succ b ab ih =>
          have t : b ≤ i := by omega
          linarith only [e b,ih t,sub b i (by omega) t hi.2 b]
      have u : R i ≤ R j := by
        rcases le_total j i with l|l
        · exact down j i hj.1 l le_rfl
        · induction j,l using Nat.le_induction with
          | base => exact le_rfl
          | succ j a ih =>
            linarith only [e j,ih (by omega),sub i j hi.1 a (by omega) j]
      dsimp only [R] at u
      linarith only [u]
    have p : (∑ d ∈ Ico 1 n, P (f d)) = ∑ d ∈ Ico 1 n, P d := by
      apply sum_nbij f
      · exact fun i hi => mem_Ico.mpr (hf.mapsTo (mem_Ico.mp hi))
      · simpa only [coe_Ico] using hf.injOn
      · simpa only [coe_Ico] using hf.surjOn
      · intros; rfl
    have q := sum_le_sum (s := Ico 1 n) fun i hi =>
      test i (f i) (mem_Ico.mp hi) (hf.mapsTo (mem_Ico.mp hi))
    rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,p,sub_self,zero_add,←mul_sum] at q
    exact q

  have variation (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (a : Fin n) (ha : ∀ j, x j ≤ x a) (ratio : ∀ j, x a ≤ 2.7*x j) (d : ℕ) :
      (∑ i ∈ range n, pad x i * |pad x (d+i)-pad x (d+1+i)|) ≤ 1.4315*x a^2 := by
    let b (i : ℕ) := if i < a.val then 1.5*x a^2 - (pad x i)^2/2 else x a*pad x i
    have bound (j : ℕ) : 0 ≤ pad x j ∧ pad x j ≤ x a := by
      unfold pad
      split
      · exact ⟨(hx _).le,ha _⟩
      · exact ⟨le_rfl,(hx a).le⟩
    have inc (i j : ℕ) (ij : i ≤ j) (aj : j ≤ a.val) : pad x i ≤ pad x j := by
      induction j,ij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih =>
        exact (ih (by omega)).trans ((shape x hx hr a ha j).1 (by omega))
    have step (i j : ℕ) (e : i ≤ j) : pad x i * |pad x j-pad x (j+1)| ≤ b j-b (j+1) := by
      by_cases h : j < a.val
      · have p := (shape x hx hr a ha j).1 h
        rw [abs_of_nonpos (sub_nonpos.mpr p)]
        have u : b (j+1) = 1.5*x a^2 - pad x (j+1)^2/2 := by
          unfold b
          split
          · rfl
          · rename_i l
            have el : pad x (j+1) = x a := by
              rw [show j+1=a.val by omega,padExpr,dif_pos a.isLt]
            rw [el];ring
        rw [u,show b j = 1.5*x a^2 - pad x j^2/2 from if_pos h]
        linarith only [mul_le_mul_of_nonneg_right (inc i j e h.le) (sub_nonneg.mpr p),
          sq_nonneg (pad x (j+1) - pad x j)]
      · have p := (shape x hx hr a ha j).2 (by omega)
        rw [abs_of_nonneg (sub_nonneg.mpr p)]
        simp only [b,if_neg h,if_neg (show ¬ j+1 < a.val by omega)]
        linarith only [mul_le_mul_of_nonneg_right (bound i).2 (sub_nonneg.mpr p)]
    have e (i : ℕ) : pad x i * |pad x (d+i)-pad x (d+1+i)| ≤ b (d+i)-b (d+(i+1)) := by
      rw [show d+1+i=d+i+1 by omega]
      exact step i (d+i) (by omega)
    apply le_trans (sum_le_sum fun i _ => e i)
    have tel := sum_range_sub' (fun i => b (d+i)) n
    simp only [Nat.add_zero] at tel
    rw [tel]
    have last : b (d+n) = 0 := by
      simp only [b,if_neg (show ¬ d+n < a.val by omega),pad,
        dif_neg (by omega : ¬d+n < n),mul_zero]
    rw [last,sub_zero]
    unfold b
    split
    · rename_i h
      rw [padExpr,dif_pos (by omega : d < n)]
      have k := sq_le_sq' (show -(2.7*x ⟨d,by omega⟩) ≤ x a by linarith [hx ⟨d,by omega⟩,hx a])
        (ratio ⟨d,by omega⟩)
      linarith only [k,sq_nonneg (x a)]
    · linarith only [mul_le_mul_of_nonneg_left (bound d).2 (hx a).le,sq_nonneg (x a)]

  have mixed (x z : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hz : ∀ i, |z i| ≤ 1)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (a : Fin n) (ha : ∀ j, x j ≤ x a) (ratio : ∀ j, x a ≤ 2.7*x j)
      (G : ℝ → ℝ) (L : ℝ) (gc : Control G L) (d t : ℕ) :
      |(bid G x z d (t+1) - bid G x z d t) -
        (bid G x z (d+1) (t+1) - bid G x z (d+1) t)| ≤ 2*(0.71575*L*x a^2) := by
    have B (j : ℕ) : 0 ≤ pad x j ∧ pad x j ≤ x a := by
      unfold pad
      split
      · exact ⟨(hx _).le,ha _⟩
      · exact ⟨le_rfl,(hx _).le⟩
    unfold bid
    simp only [←sum_sub_distrib,←mul_sub,Nat.cast_succ]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (b := L * ∑ i ∈ range n, pad x i * |pad x (d+i)-pad x (d+1+i)|)
    · rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul]
      have m : |pad z i| ≤ 1 := by rw [padExpr,dif_pos (mem_range.mp hi)];exact hz _
      have p := gc.2.2 (t:ℝ) _ _ (Nat.cast_nonneg _)
        (mul_nonneg (B i).1 (B (d+i)).1) (mul_nonneg (B i).1 (B (d+1+i)).1)
      rw [←mul_sub (pad x i) _ _,abs_mul,abs_of_nonneg (B i).1] at p
      apply le_trans (mul_le_mul m p (abs_nonneg _) zero_le_one)
      rw [one_mul]
    · linarith only [mul_le_mul_of_nonneg_left (variation x hx hr a ha ratio d) gc.2.1]

  have orient (x z : Fin n → ℝ) (G : ℝ → ℝ) (g0 : G 0 = 0)
      (f : ℕ → ℕ) (_h : f 0 = 0) :
      (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then z i*G (weighted x f i j) else 0) =
      ∑ d ∈ Ico 1 n, bid G x z d (f d) := by
    let B (d : ℕ) (i j : Fin n) :=
      if j.val = d+i.val then z i * G (weighted x f i j) else 0
    have each (d : ℕ) (i : Fin n) :
        (∑ j, B d i j) = pad z i.val * G (f d * (pad x i.val * pad x (d+i.val))) := by
      simp only [pad,dif_pos i.isLt]
      split
      · rename_i hi
        let k : Fin n := ⟨d+i.val,hi⟩
        rw [sum_eq_single_of_mem k (mem_univ k)]
        · have dis0 : dis i k = d := by simp only [dis,k];omega
          dsimp only [B]
          rw [if_pos (show k.val=d+i.val from rfl),weightedExpr,dis0,mul_comm (x i*x k)]
        · intro j _ hk
          exact if_neg (fun e => hk (Fin.ext e))
      · simp only [mul_zero,g0]
        exact sum_eq_zero fun j _ => if_neg (by omega)
    have expand (d : ℕ) : bid G x z d (f d) = ∑ i, ∑ j, B d i j := by
      simp_rw [each]
      unfold bid
      rw [← Fin.sum_univ_eq_sum_range (fun i => pad z i * G (f d * (pad x i * pad x (d+i)))) n]
    simp_rw [expand]
    rw [sum_comm (s:=Ico 1 n) (t:=univ)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s:=Ico 1 n) (t:=univ)]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : i.val < j.val
    · have d : j.val-i.val ∈ Ico 1 n := mem_Ico.mpr (by omega)
      rw [if_pos a,sum_eq_single_of_mem _ d]
      · exact (if_pos (by omega : j.val = j.val-i.val+i.val)).symm
      · exact fun b _ l => if_neg (by omega)
    · rw [if_neg a]
      symm
      exact sum_eq_zero fun d hd => if_neg (by have := mem_Ico.mp hd; omega)

  have full (hn : 3 ≤ n) (x z : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (G : ℝ → ℝ) (g0 : G 0 = 0)
      (f : ℕ → ℕ) (h : f 0 = 0) :
      (∑ i, ∑ j, z i*G (weighted x f i j)) =
        (∑ d ∈ Ico 1 n, bid G x z d (f d)) +
        (∑ d ∈ Ico 1 n, bid G x (fun i => z i.rev) d (f d)) := by
    let low (w : Fin n → ℝ) (i j : Fin n) := if i.val < j.val then w i*G (weighted x f i j) else 0
    let r (i : Fin n) := z i.rev
    have e (i j : Fin n) : z i*G (weighted x f i j) = low z i j + low r i.rev j.rev := by
      have dr : dis i.rev j.rev = dis i j := by simp only [dis,Fin.val_rev];omega
      have ar : weighted x f i.rev j.rev = weighted x f i j := by
        simp only [weighted,dr,reflect hn x hx hr]
      dsimp only [low,r]
      rw [ar,Fin.rev_rev]
      simp only [Fin.val_rev]
      split_ifs
      · omega
      · exact (add_zero _).symm
      · exact (zero_add _).symm
      · have z0 : dis i j = 0 := by unfold dis;omega
        simp [weighted,z0,h,g0]
    have re (V : Fin n → ℝ) : ∑ i : Fin n, V i.rev = ∑ i, V i := by
      apply sum_nbij Fin.rev
      · exact fun _ _ => mem_univ _
      · intro i _ j _ u; simpa using congrArg Fin.rev u
      · exact fun j _ => ⟨j.rev,mem_univ _,by simp⟩
      · intros; rfl
    simp_rw [e,sum_add_distrib]
    rw [←orient x z G g0 f h,←orient x r G g0 f h]
    have k (i : Fin n) : (∑ j : Fin n, low r i.rev j.rev) = ∑ j, low r i.rev j := re (low r i.rev)
    simp_rw [k]
    exact congrArg (_ + ·) (re (fun i => ∑ j, low r i j))

  have cost (hn : 3 ≤ n) (x z : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hz : ∀ i, |z i| ≤ 1)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (a : Fin n) (ha : ∀ j, x j ≤ x a) (ratio : ∀ j, x a ≤ 2.7*x j)
      (G : ℝ → ℝ) (L : ℝ) (gc : Control G L)
      (f : ℕ → ℕ) (h : f 0 = 0) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
      (∑ i, ∑ j, z i*G (weighted x f i j)) - (∑ i, ∑ j, z i*G (weighted x id i j)) ≤
        1.4315*L*x a^2*energy n f := by
    have first := dual (bid G x z) (0.71575*L*x a^2)
      (fun d _ _ t => mixed x z hx hz hr a ha ratio G L gc d t) f hf
    have second := dual (bid G x (fun i => z i.rev)) (0.71575*L*x a^2)
      (fun d _ _ t => mixed x (fun i => z i.rev) hx (fun i => hz i.rev) hr a ha ratio G L gc d t) f hf
    rw [full hn x z hx hr G gc.1 f h,full hn x z hx hr G gc.1 id rfl]
    simp only [id_eq]
    linarith only [first,second]

  have row_cost (hn : 3 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (a : Fin n) (ha : ∀ j, x j ≤ x a) (ratio : ∀ j, x a ≤ 2.7*x j)
      (f : ℕ → ℕ) (h : f 0 = 0) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
      rows (fun i j => weighted x f i j-weighted x id i j) ≤ 1.4315*x a^2*energy n f := by
    let R (i : Fin n) := (∑ j, weighted x f i j) - ∑ j, weighted x id i j
    let z (i : Fin n) : ℝ := if 0 ≤ R i then 1 else -1
    have hz (i : Fin n) : |z i| ≤ 1 := by unfold z;split <;> norm_num
    have eq (i : Fin n) : |R i| = z i*R i := by
      unfold z
      split
      · rename_i hi;rw [abs_of_nonneg hi,one_mul]
      · rename_i hi;rw [abs_of_neg (lt_of_not_ge hi),neg_one_mul]
    have gc : Control id 1 := by
      refine ⟨rfl,zero_le_one,?_⟩
      intro t u v _ _ _
      simp only [id_eq,add_mul,one_mul,add_sub_cancel_left,le_refl]
    have p := cost hn x z hx hz hr a ha ratio _ _ gc f h hf
    simp only [id_eq,←mul_sum,mul_one,←sum_sub_distrib,←mul_sub] at p
    unfold rows
    simp only [sum_sub_distrib]
    change (∑ i, |R i|) ≤ _
    simp_rw [eq]
    dsimp only [R]
    simp only [←sum_sub_distrib]
    exact p
  exact ⟨cost, row_cost⟩

/- A Lipschitz minorant of the cubic with its affine part removed. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
lemma extension (_n : ℕ) :
  let J (v : ℝ) := if v ≤ 2 then (v-1)^3-1.5*v+1 else 1.5*v-4
  let _D (x : ℝ) := if x ≤ 2 then 3*(x-1)^2-1.5 else 1.5
  let Control (G : ℝ → ℝ) (L : ℝ) := G 0 = 0 ∧ 0 ≤ L ∧
    ∀ h u v : ℝ, 0 ≤ h → 0 ≤ u → 0 ≤ v →
      |(G ((h+1)*u) - G (h*u)) - (G ((h+1)*v)-G (h*v))| ≤ L*|u-v|
  (∀ (v : ℝ),
    J v ≤ (v-1)^3-1.5*v+1) ∧
    (∀ (x y : ℝ) (_x0 : 0 ≤ x) (_y0 : 0 ≤ y),
    |J x-J y| ≤ 1.5*|x-y|) ∧
    (Control (fun x => -J x) 13.5) := by
  intro J D Control
  have JExpr (v : ℝ) : J v = if v ≤ 2 then (v-1)^3-1.5*v+1 else 1.5*v-4 := rfl
  have DExpr (x : ℝ) : D x = if x ≤ 2 then 3*(x-1)^2-1.5 else 1.5 := rfl

  have tail (v : ℝ) (hv : 2 ≤ v) : J v = 1.5*v-4 := by
    unfold J
    split
    · rename_i h
      rw [le_antisymm h hv]; norm_num
    · rfl

  have lower (v : ℝ) : J v ≤ (v-1)^3-1.5*v+1 := by
    unfold J
    split
    · exact le_rfl
    · rename_i h
      linarith only [mul_nonneg (sq_nonneg (v-2)) (show 0 ≤ v+1 by linarith)]

  have lipLow (x y : ℝ) (x0 : 0 ≤ x) (xy : x ≤ y) (y2 : y ≤ 2) :
      |J y-J x| ≤ 1.5*(y-x) := by
    rw [JExpr,JExpr,if_pos y2,if_pos (xy.trans y2)]
    have u : x^2+x*y+y^2-3*(x+y)+1.5 ≤ 1.5 := by
      linarith only [sq_nonneg (x-y),mul_nonneg x0 (sub_nonneg.mpr (xy.trans y2)),
        mul_nonneg (x0.trans xy) (sub_nonneg.mpr y2)]
    have l : -1.5 ≤ x^2+x*y+y^2-3*(x+y)+1.5 := by
      linarith only [sq_nonneg (x-1),sq_nonneg (y-1),sq_nonneg (x+y-2)]
    exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_right l (sub_nonneg.mpr xy)],
      by linarith only [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr xy)]⟩

  have lipOrd (x y : ℝ) (x0 : 0 ≤ x) (xy : x ≤ y) :
      |J y-J x| ≤ 1.5*(y-x) := by
    rcases le_total y 2 with h|h
    · exact lipLow x y x0 xy h
    rw [tail _ h]
    rcases le_total x 2 with l|l
    · have p := lipLow x 2 x0 l le_rfl
      rw [tail _ le_rfl] at p
      exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp p).1,(abs_le.mp p).2,h])
    · rw [tail _ l]
      exact abs_le.mpr (by constructor <;> linarith only [xy])

  have lip (x y : ℝ) (x0 : 0 ≤ x) (y0 : 0 ≤ y) : |J x-J y| ≤ 1.5*|x-y| := by
    rcases le_total y x with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      exact lipOrd y x y0 l
    · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr l)]
      exact lipOrd x y x0 l

  have quad (x y : ℝ) (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
      |J y - J x - D x*(y-x)| ≤ 3*(y-x)^2 := by
    by_cases h : x ≤ 2
    · have t : J x = (x-1)^3-1.5*x+1 := if_pos h
      rw [DExpr,if_pos h,t]
      rcases le_total y 2 with p|p
      · rw [JExpr,if_pos p]
        apply abs_le.mpr
        constructor
        · linarith only [mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ y+2*x by linarith)]
        · linarith only [mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ 6-y-2*x by linarith)]
      · rw [tail _ p]
        have g := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p)
        exact abs_le.mpr (by constructor <;> linarith only [sq_nonneg (y-2), mul_nonneg (sq_nonneg (2-x)) (sub_nonneg.mpr h),mul_nonneg g (sub_nonneg.mpr h), mul_nonneg (sq_nonneg (2-x)) (show 0 ≤ 2*x+2 by linarith),g,mul_nonneg x0 g])
    · rw [DExpr,if_neg h,tail _ (le_of_not_ge h)]
      rcases le_total y 2 with p|p
      · rw [JExpr,if_pos p]
        have z := mul_nonneg (show 0 ≤ x-2 by linarith) (show 0 ≤ x+2-2*y by linarith)
        exact abs_le.mpr (by constructor <;> linarith only [z,sq_nonneg (y-x), mul_nonneg (sq_nonneg (y-2)) (sub_nonneg.mpr p), mul_nonneg (sq_nonneg (y-2)) (show 0 ≤ y+1 by linarith)])
      · rw [tail _ p]
        exact abs_le.mpr (by constructor <;> linarith only [sq_nonneg (y-x)])

  have box (a p q : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q) :
      |J (a+p+q)-J (a+q)-(J (a+p)-J a)| ≤ 6*p*q := by
    by_cases z : p+q = 0
    · rw [show p = 0 by linarith,show q = 0 by linarith];simp
    have h : 0 < p+q := lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm z)
    have s := abs_le.mp (quad (a+p) a (by positivity) ha)
    have t := abs_le.mp (quad (a+p) (a+p+q) (by positivity) (by positivity))
    have u := abs_le.mp (quad (a+q) a (by positivity) ha)
    have v := abs_le.mp (quad (a+q) (a+p+q) (by positivity) (by positivity))
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_left _ h
      linarith only [mul_le_mul_of_nonneg_left s.1 hq,mul_le_mul_of_nonneg_left t.1 hp,
        mul_le_mul_of_nonneg_left u.1 hp,mul_le_mul_of_nonneg_left v.1 hq]
    · apply le_of_mul_le_mul_left _ h
      linarith only [mul_le_mul_of_nonneg_left s.2 hq,mul_le_mul_of_nonneg_left t.2 hp,
        mul_le_mul_of_nonneg_left u.2 hp,mul_le_mul_of_nonneg_left v.2 hq]

  have diff (h u v : ℝ) (hh : 0 ≤ h) (hu : 0 ≤ u) (le : u ≤ v) :
      |(J ((h+1)*v)-J (h*v))-(J ((h+1)*u)-J (h*u))| ≤ 13.5*(v-u) := by
    have hv := hu.trans le
    rw [add_mul h 1 v,add_mul h 1 u,one_mul,one_mul]
    have l := lipOrd (h*v+u) (h*v+v) (by positivity) (by linarith)
    have r : |J (h*v+u)-J (h*v)-(J (h*u+u)-J (h*u))| ≤ 12*(v-u) := by
      rcases le_total (h*u) 2 with e|e
      · have s := box (h*u) u (h*(v-u)) (by positivity) hu (mul_nonneg hh (sub_nonneg.mpr le))
        rw [show h*u+u+h*(v-u) = h*v+u by ring,show h*u+h*(v-u)=h*v by ring] at s
        linarith only [s,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr le)]
      · have g : 2 ≤ h*v := e.trans (mul_le_mul_of_nonneg_left le hh)
        rw [tail _ (by linarith : 2 ≤ h*v+u),tail _ g,tail _ (by linarith : 2 ≤ h*u+u),tail _ e]
        apply abs_le.mpr
        constructor <;> linarith only [le]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp l).1,(abs_le.mp l).2,(abs_le.mp r).1,(abs_le.mp r).2]

  have negative : Control (fun x => -J x) 13.5 := by
    refine ⟨by norm_num [J],by norm_num,?_⟩
    intro h u v hh hu hv
    simp only [neg_sub_neg]
    rcases le_total u v with e|e
    · rw [abs_sub_comm u v,abs_of_nonneg (sub_nonneg.mpr e)]
      convert diff h u v hh hu e using 2
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr e)]
      rw [abs_sub_comm]
      convert diff h v u hh hv e using 2
      ring
  exact ⟨lower, lip, negative⟩

/- Comparison at every order at least 61, without a displacement cutoff. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
lemma cubic (n : ℕ) :
  let dis (i j : Fin n) : ℕ := ((i.val:ℤ)-j.val).natAbs
  let weighted (x : Fin n → ℝ) (f : ℕ → ℕ) : (Fin n → Fin n → ℝ) :=
    fun i j => x i*x j * f (dis i j)
  let _rows (A : (Fin n → Fin n → ℝ)) := ∑ i, |∑ j, A i j|
  let _mass (A : (Fin n → Fin n → ℝ)) := ∑ i, ∑ j, |A i j|
  let cube (A : (Fin n → Fin n → ℝ)) := ∑ i, ∑ j, (A i j - 1)^3
  let energy (n : ℕ) (f : ℕ → ℕ) := ∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2
  let _J (v : ℝ) := if v ≤ 2 then (v-1)^3-1.5*v+1 else 1.5*v-4
  let _Control (G : ℝ → ℝ) (L : ℝ) := G 0 = 0 ∧ 0 ≤ L ∧
    ∀ h u v : ℝ, 0 ≤ h → 0 ≤ u → 0 ≤ v →
      |(G ((h+1)*u) - G (h*u)) - (G ((h+1)*v)-G (h*v))| ≤ L*|u-v|
  let _Positive (B : Fin n → Fin n → ℝ) :=
    ∀ z : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, B i j * (z i * z j)
  (∀ (_hn : 61 ≤ n) (f : ℕ → ℕ) (_h0 : f 0 = 0)
    (_hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
    (x y : Fin n → ℝ) (_hx : ∀ i, 0 < x i) (_hy : ∀ i, 0 < y i)
    (_xr : ∀ i, ∑ j, weighted x id i j = (n:ℝ))
    (_yr : ∀ i, ∑ j, weighted y f i j = (n:ℝ)),
    cube (weighted x id) - cube (weighted y f) ≤ ((n:ℝ)-6)/8 * energy n f) := by
  intro dis weighted rows mass cube energy J Control Positive
  have distance_powers : ∀ (x : Fin n → ℝ) (hn : 0 < n) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (k : ℕ),
      Positive (fun i j => (1-x i*x j*(dis i j:ℝ))^k) := (gram n)
  have distance_symm : ∀ (i j : Fin n),
      dis i j = dis j i := ((rankBound n).2)
  have caps : ∀ (hn : 61 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (a : Fin n) (ha : ∀ j, x j ≤ x a),
      (n:ℝ)*x a^2 ≤ 9.3 ∧ x a*(∑ j, x j) ≤ 5.4 ∧ (∀ j, x a ≤ 2.7*x j) ∧ (n:ℝ)-1 ≤ 2*∑ j, x j/x a := ((geometry n).2.2)
  have stability : ∀ (hn : 57 ≤ n) (f : ℕ → ℕ) (h0 : f 0 = 0)
      (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
      (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
      (a : Fin n) (ha : ∀ j, x j ≤ x a) (low : (n:ℝ)-1 ≤ 2*∑ j, x j/x a),
      mass (fun i j => weighted y f i j-weighted x f i j) ≤
        12*rows (fun i j => weighted y f i j-weighted x f i j) := ((rankBound n).1)
  have cost : ∀ (hn : 3 ≤ n) (x z : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hz : ∀ i, |z i| ≤ 1)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (a : Fin n) (ha : ∀ j, x j ≤ x a) (ratio : ∀ j, x a ≤ 2.7*x j)
      (G : ℝ → ℝ) (L : ℝ) (gc : Control G L)
      (f : ℕ → ℕ) (h : f 0 = 0) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)),
      (∑ i, ∑ j, z i*G (weighted x f i j)) - (∑ i, ∑ j, z i*G (weighted x id i j)) ≤
        1.4315*L*x a^2*energy n f := ((transport n).1)
  have row_cost : ∀ (hn : 3 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n)
      (a : Fin n) (ha : ∀ j, x j ≤ x a) (ratio : ∀ j, x a ≤ 2.7*x j)
      (f : ℕ → ℕ) (h : f 0 = 0) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)),
      rows (fun i j => weighted x f i j-weighted x id i j) ≤ 1.4315*x a^2*energy n f := ((transport n).2)
  have lower : ∀ (v : ℝ),
      J v ≤ (v-1)^3-1.5*v+1 := ((extension n).1)
  have lip : ∀ (x y : ℝ) (x0 : 0 ≤ x) (y0 : 0 ≤ y),
      |J x-J y| ≤ 1.5*|x-y| := ((extension n).2.1)
  have negative : Control (fun x => -J x) 13.5 := ((extension n).2.2)
  have minor (B : (Fin n → Fin n → ℝ)) (p : Positive B) (i j : Fin n) :
      0 ≤ B i i+B j i+(B i j+B j j) := by
    let w (k : Fin n) : ℝ := (if k = i then 1 else 0) + (if k = j then 1 else 0)
    have probe (v : Fin n → ℝ) : (∑ k, v k*w k) = v i+v j := by
      simp only [w,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib]
      simp
    have h := p w
    have e (k : Fin n) : (∑ l, B k l * (w k * w l)) = B k i*w k + B k j*w k := by
      simp_rw [←mul_assoc]
      exact probe (fun l => B k l * w k)
    simp_rw [e,sum_add_distrib] at h
    rw [probe (fun k => B k i),probe (fun k => B k j)] at h
    exact h

  have max_two (x : Fin n → ℝ) (hn : 0 < n) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (dis i j:ℝ)*x j) = n) (i j : Fin n) :
      weighted x id i j ≤ 2 := by
    have h := minor _ (distance_powers x hn hx hr 1) i j
    have zero (k : Fin n) : dis k k = 0 := by simp [dis]
    simp only [pow_one,zero,Nat.cast_zero,mul_zero,distance_symm j i] at h
    unfold weighted
    simp only [id_eq]
    linarith only [h]

  have massShift (U V : (Fin n → Fin n → ℝ)) (ur : ∀ i, ∑ j, U i j = (n:ℝ))
      (vr : ∀ i, ∑ j, V i j = (n:ℝ))
      (bound : ∀ i j, U i j ≤ 2) :
      cube U - cube V ≤ (∑ i, ∑ j, J (U i j)) - ∑ i, ∑ j, J (V i j) := by
    have row (i : Fin n) :
        (∑ j, (U i j - 1)^3) - (∑ j, (V i j - 1)^3) ≤
          (∑ j, J (U i j)) - ∑ j, J (V i j) := by
      have h := sum_le_sum (s:=univ) (fun j _ => lower (V i j))
      have e (j : Fin n) : J (U i j) = (U i j-1)^3-1.5*U i j+1 := if_pos (bound i j)
      simp_rw [e]
      simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,ur,vr] at h ⊢
      linarith only [h]
    unfold cube
    rw [←sum_sub_distrib,←sum_sub_distrib]
    exact sum_le_sum fun i _ => row i

  have massError (W V : (Fin n → Fin n → ℝ)) (wp : ∀ i j, 0 ≤ W i j) (vp : ∀ i j, 0 ≤ V i j) :
      (∑ i, ∑ j, J (W i j)) - (∑ i, ∑ j, J (V i j)) ≤
        1.5*mass (fun i j => V i j-W i j) := by
    unfold mass
    rw [←sum_sub_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [←sum_sub_distrib,mul_sum]
    refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_sub_comm]
    exact lip _ _ (vp i j) (wp i j)

  have toRows (x : Fin n → ℝ)
      (xr : ∀ i, ∑ j, weighted x id i j = (n:ℝ)) (i : Fin n) :
      x i * (∑ j, (dis i j:ℝ)*x j) = n := by
    rw [←xr i,mul_sum]
    exact sum_congr rfl fun j _ => by simp only [weighted,id_eq];ring

  have mainBound (hn : 61 ≤ n) (f : ℕ → ℕ) (h0 : f 0 = 0)
      (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
      (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
      (xr : ∀ i, ∑ j, weighted x id i j = (n:ℝ))
      (yr : ∀ i, ∑ j, weighted y f i j = (n:ℝ)) :
      (n:ℝ)*(cube (weighted x id) - cube (weighted y f)) ≤ 419.357925 * energy n f := by
    obtain ⟨a,_,ma⟩ := exists_max_image univ x ⟨⟨0,by omega⟩,mem_univ _⟩
    have ha (j : Fin n) := ma j (mem_univ _)
    have hr := toRows x xr
    obtain ⟨square,_,ratio,low⟩ := caps hn x hx hr a ha
    have p := cost (by omega) x (fun _ => 1) hx (by simp) hr a ha ratio (fun v => -J v) 13.5 negative f h0 hf
    simp only [one_mul,sum_neg_distrib] at p
    have rr := row_cost (by omega) x hx hr a ha ratio f h0 hf
    have rwc := stability (by omega) f h0 hf x y hx hy a ha low
    have ren : rows (fun i j => weighted y f i j-weighted x f i j) =
        rows (fun i j => weighted x f i j-weighted x id i j) := by
      unfold rows
      simp only [sum_sub_distrib,xr,yr,abs_sub_comm (n:ℝ)]
    rw [ren] at rwc
    have s := massShift _ _ xr yr (max_two x (by omega) hx hr)
    have v := massError (weighted x f) (weighted y f)
      (fun i j => mul_nonneg (mul_pos (hx i) (hx j)).le (Nat.cast_nonneg _))
      (fun i j => mul_nonneg (mul_pos (hy i) (hy j)).le (Nat.cast_nonneg _))
    have gg : cube (weighted x id) - cube (weighted y f) ≤
        1.4315 * (13.5+1.5*12)*x a^2*energy n f := by
      linarith only [s,p,rr,rwc,v]
    have nn : 0 ≤ energy n f := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_right square nn,
      mul_le_mul_of_nonneg_left gg (Nat.cast_nonneg (α:=ℝ) n)]

  have all_orders (hn : 61 ≤ n) (f : ℕ → ℕ) (h0 : f 0 = 0)
      (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
      (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
      (xr : ∀ i, ∑ j, weighted x id i j = (n:ℝ))
      (yr : ∀ i, ∑ j, weighted y f i j = (n:ℝ)) :
      cube (weighted x id) - cube (weighted y f) ≤ ((n:ℝ)-6)/8 * energy n f := by
    have N : (61:ℝ) ≤ n := by exact_mod_cast hn
    have h : 419.357925 ≤ (n:ℝ)*(((n:ℝ)-6)/8) := by linarith only [N,sq_nonneg (n-61:ℝ)]
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by linarith)
    rw [←mul_assoc (n:ℝ)]
    exact (mainBound hn f h0 hf x y hx hy xr yr).trans
      (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _))
  exact all_orders

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a085807_R2_H1_R2_H2_R1_H1_R1.H2 := by
  intro lo mid n f hn hz hf S sf sc x y hx hy X Y xr xc yr yc
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  rcases hs.eq_or_lt with h|h
  · have e : X = Y := same f hz h.symm x y hx hy xr xc yr yc
    rw [e,sub_self,←h,mul_zero]
  by_cases small : n ≤ 20
  · exact lo n f hn small hz hf h sf sc x y hx hy xr xc yr yc
  by_cases finite : n ≤ 60
  · exact mid n f (by omega) finite hz hf h sf sc x y hx hy xr xc yr yc
  have tx : ∀ i, ∑ j, x i*x j*(toeplitzMatrix n id i j:ℝ) = (n:ℝ) := by
    simpa only [X,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_eq_zero] using xr
  have ty : ∀ i, ∑ j, y i*y j*(toeplitzMatrix n f i j:ℝ) = (n:ℝ) := by
    simpa only [Y,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_eq_zero] using yr
  rw [if_neg (by omega : ¬n ≤ 19),Nat.cast_sub (by omega : 6 ≤ n),Nat.cast_ofNat]
  simp only [X,Y,S,toeplitzMatrix,Int.cast_natCast] at tx ty ⊢
  exact cubic n (by omega) f hz hf x y hx hy tx ty

end OMA.R_oeis_a085807_R2_H1_R2_H2_R1_H1_R1_H2_R1
