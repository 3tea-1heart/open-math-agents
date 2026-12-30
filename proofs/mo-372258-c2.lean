import OMAStatements.S_mo_372258_c2

-- Touchard's recurrence. The polynomial below was found by matching
-- coefficients for the change of variables (a,b,x,y) -> (a+b,b,x,y-x).
-- The point criterion then follows as in Chris Wuthrich's comment.
namespace OMA.P_mo_372258_c2
open Finset OMA.S_mo_372258_c2

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def space (n : ℕ) : Finset Quad :=
  let s := Icc 1 n
  (s ×ˢ s ×ˢ s ×ˢ s).filter fun (a,b,x,y) => a*x+b*y = n

theorem memSpace {n a b x y : ℕ} :
    (a,b,x,y) ∈ space n ↔ 0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧ a*x+b*y = n := by
  simp only [space, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha,_⟩,⟨hb,_⟩,⟨hx,_⟩,⟨hy,_⟩⟩,e⟩
    exact ⟨ha,hb,hx,hy,e⟩
  · rintro ⟨ha,hb,hx,hy,e⟩
    have h1 := Nat.mul_le_mul_left a hx
    have h2 := Nat.mul_le_mul_left b hy
    have h3 := Nat.mul_le_mul_right x ha
    have h4 := Nat.mul_le_mul_right y hb
    have h5 : x ≤ a*x := by simpa using h3
    have h6 : y ≤ b*y := by simpa using h4
    exact ⟨⟨⟨ha,by omega⟩,⟨hb,by omega⟩,⟨hx,by omega⟩,⟨hy,by omega⟩⟩,e⟩

def F (a b x y : ℤ) : ℤ :=
  a^4*x^2 + b^4*y^2 - 6*a^3*b*x^2 - 6*a*b^3*y^2 -
  8*a*b*(a^2+b^2)*x*y + 6*a^2*b^2*(x^2+3*x*y+y^2)

def value (q : Quad) : ℤ := F q.1 q.2.1 q.2.2.1 q.2.2.2

def target (n : ℕ) (q : Quad) : ℤ :=
  6 * (q.1 : ℤ) * q.2.1 * (3*(n : ℤ)^2 - 5*((q.1 : ℤ)*q.2.2.1)^2 -
    5*((q.2.1 : ℤ)*q.2.2.2)^2)

theorem diff (a b x y : ℤ) :
    F a b x y - F (a+b) b x (y-x) =
      6*a*b*(3*(a*x+b*y)^2-5*(a*x)^2-5*(b*y)^2) := by
  unfold F
  ring

def flipQ (q : Quad) : Quad := (q.2.1,q.1,q.2.2.2,q.2.2.1)

theorem flipSum (n : ℕ) (f : Quad → ℤ) :
    ∑ q ∈ space n, f (flipQ q) = ∑ q ∈ space n, f q := by
  refine sum_bij (fun q _ => flipQ q) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b,x,y⟩ h
    obtain ⟨ha,hb,hx,hy,e⟩ := memSpace.mp h
    exact memSpace.mpr ⟨hb,ha,hy,hx,by rw [add_comm,e]⟩
  · intro q _ r _ e
    exact congrArg flipQ e
  · rintro ⟨a,b,x,y⟩ h
    obtain ⟨ha,hb,hx,hy,e⟩ := memSpace.mp h
    exact ⟨(b,a,y,x),memSpace.mpr ⟨hb,ha,hy,hx,by rw [add_comm,e]⟩,rfl⟩

def correction (q : Quad) : ℤ :=
  if q.2.2.1 < q.2.2.2 then
    F (q.1 + (q.2.1 : ℤ)) q.2.1 q.2.2.1 ((q.2.2.2 : ℤ)-q.2.2.1)
  else 0

def edge (q : Quad) : ℤ :=
  if q.2.2.1 = q.2.2.2 then F (q.1 + (q.2.1 : ℤ)) q.2.1 q.2.2.1 0 else 0

def side (q : Quad) : ℤ := if q.1 > q.2.1 then value q else 0

def diag (q : Quad) : ℤ := if q.1 = q.2.1 then value q else 0

theorem shear (n : ℕ) :
    ∑ q ∈ space n, correction q = ∑ q ∈ space n, side q := by
  unfold correction side
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun q _ => (q.1+q.2.1,q.2.1,q.2.2.1,q.2.2.2-q.2.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,x,y⟩ h
    obtain ⟨h,lt⟩ := mem_filter.mp h
    obtain ⟨ha,hb,hx,hy,e⟩ := memSpace.mp h
    refine mem_filter.mpr ⟨memSpace.mpr ⟨by omega,hb,hx,by omega,?_⟩,by dsimp; omega⟩
    dsimp at lt
    dsimp
    rw [add_mul, Nat.mul_sub]
    have := Nat.mul_le_mul_left b lt.le
    omega
  · rintro ⟨a,b,x,y⟩ h ⟨c,d,u,v⟩ k eq
    have h1 := (mem_filter.mp h).2
    have h2 := (mem_filter.mp k).2
    change (a+b,b,x,y-x) = (c+d,d,u,v-u) at eq
    simp only [Prod.mk.injEq] at eq
    dsimp at h1 h2
    obtain ⟨hab,rfl,rfl,hy⟩ := eq
    simp [show a = c by omega,show y = v by omega]
  · rintro ⟨a,b,x,y⟩ h
    obtain ⟨h,lt⟩ := mem_filter.mp h
    obtain ⟨ha,hb,hx,hy,e⟩ := memSpace.mp h
    dsimp at lt
    refine ⟨(a-b,b,x,y+x),mem_filter.mpr ⟨memSpace.mpr ⟨by omega,hb,hx,by omega,?_⟩,
      by dsimp; omega⟩,?_⟩
    · rw [Nat.sub_mul, mul_add]
      have := Nat.mul_le_mul_right x lt.le
      omega
    · simp [Nat.sub_add_cancel lt.le]
  · rintro ⟨a,b,x,y⟩ h
    have lt := (mem_filter.mp h).2
    dsimp at lt
    simp [value, Nat.cast_sub lt.le]

theorem cancel (n : ℕ) :
    ∑ q ∈ space n, target n q = ∑ q ∈ space n, diag q - ∑ q ∈ space n, edge q := by
  have h : ∑ q ∈ space n, target n q =
      ∑ q ∈ space n, (diag q + side q + side (flipQ q) -
        (correction q + correction (flipQ q)) - edge q) := by
    apply sum_congr rfl
    rintro ⟨a,b,x,y⟩ hq
    have e := ((memSpace.mp hq).2.2).2.2
    subst n
    simp only [target, diag, side, correction, edge, flipQ, value, Nat.cast_add, Nat.cast_mul]
    have sideEq : (if a = b then F a b x y else 0) +
        (if a > b then F a b x y else 0) + (if b > a then F b a y x else 0) = F a b x y := by
      have hs : F b a y x = F a b x y := by unfold F; ring
      rw [hs]
      split_ifs <;> omega
    erw [sideEq]
    change _ = F a b x y - ((if x < y then F (a+(b:ℤ)) b x ((y:ℤ)-x) else 0) +
      (if y < x then F (b+(a:ℤ)) a y ((x:ℤ)-y) else 0)) - (if x = y then F (a+(b:ℤ)) b x 0 else 0)
    rcases lt_trichotomy x y with h | h | h
    · rw [if_pos h, if_neg h.not_gt, if_neg h.ne, add_zero, sub_zero]
      exact (diff _ _ _ _).symm
    · subst y
      simp only [lt_self_iff_false, if_false, if_true, add_zero, sub_zero]
      convert (diff (a : ℤ) b x x).symm using 1
      ring
    · rw [if_neg h.not_gt, if_pos h, if_neg h.ne', zero_add, sub_zero]
      unfold F
      ring
  rw [h, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, flipSum n side, flipSum n correction, shear]
  ring

def splits (n : ℕ) := n.divisors.sigma fun d => Ico 1 (n/d)

theorem memSplits {n d i : ℕ} : (⟨d,i⟩ : Σ _ : ℕ, ℕ) ∈ splits n ↔
    d ∣ n ∧ n ≠ 0 ∧ 0 < i ∧ i < n/d := by
  simp [splits, Nat.mem_divisors, and_assoc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

theorem ds (n : ℕ) (hn : 0 < n) :
    ∑ q ∈ space n, diag q =
      ∑ d ∈ n.divisors, ∑ _i ∈ Ico 1 (n/d), (n : ℤ)^2 * (d : ℤ)^2 := by
  unfold diag
  rw [← sum_filter, sum_sigma']
  refine sum_bij (fun q _ => ⟨q.1,q.2.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,x,y⟩ h
    obtain ⟨h,eq⟩ := mem_filter.mp h
    obtain ⟨ha,hb,hx,hy,e⟩ := memSpace.mp h
    dsimp at eq
    subst b
    rw [← mul_add] at e
    exact memSplits.mpr ⟨⟨x+y,e.symm⟩,hn.ne',hx,by change x < n/a; rw [← e,Nat.mul_div_cancel_left _ ha]; omega⟩
  · rintro ⟨a,b,x,y⟩ h ⟨c,d,u,v⟩ k eq
    have h1 := (mem_filter.mp h).2
    have h2 := (mem_filter.mp k).2
    obtain ⟨ha,_,_,_,e⟩ := memSpace.mp (mem_filter.mp h).1
    have e' := ((memSpace.mp (mem_filter.mp k).1).2.2).2.2
    dsimp at h1 h2
    subst b d
    have ac := congrArg Sigma.fst eq
    dsimp at ac
    subst c
    have xu := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) eq
    dsimp at xu
    subst u
    rw [← mul_add] at e e'
    have := Nat.eq_of_mul_eq_mul_left ha (e.trans e'.symm)
    simp [show y = v by omega]
  · rintro ⟨d,i⟩ h
    obtain ⟨hd,_,hi,lt⟩ := memSplits.mp h
    have dp := Nat.pos_of_dvd_of_pos hd hn
    refine ⟨(d,d,i,n/d-i),mem_filter.mpr ⟨memSpace.mpr ⟨dp,dp,hi,by omega,?_⟩,rfl⟩,rfl⟩
    rw [← mul_add, Nat.add_sub_of_le lt.le,Nat.mul_div_cancel' hd]
  · rintro ⟨a,b,x,y⟩ h
    have eq := (mem_filter.mp h).2
    have e := ((memSpace.mp (mem_filter.mp h).1).2.2).2.2
    dsimp at eq
    subst b n
    simp only [value,F,Nat.cast_add,Nat.cast_mul]
    ring

theorem es (n : ℕ) (hn : 0 < n) :
    ∑ q ∈ space n, edge q =
      ∑ t ∈ n.divisors, ∑ i ∈ Ico 1 (n/t),
        (n : ℤ)^2 * ((n/t : ℕ)^2 - 6*(n/t : ℕ)*(i : ℤ) + 6*(i : ℤ)^2) := by
  unfold edge
  rw [← sum_filter, sum_sigma']
  refine sum_bij (fun q _ => ⟨q.2.2.1,q.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,x,y⟩ h
    obtain ⟨h,eq⟩ := mem_filter.mp h
    obtain ⟨ha,hb,hx,hy,e⟩ := memSpace.mp h
    dsimp at eq
    subst y
    rw [← add_mul] at e
    exact memSplits.mpr ⟨⟨a+b,by rw [mul_comm,e]⟩,hn.ne',hb,by change b < n/x; rw [← e,Nat.mul_div_cancel _ hx]; omega⟩
  · rintro ⟨a,b,x,y⟩ h ⟨c,d,u,v⟩ k eq
    have h1 := (mem_filter.mp h).2
    have h2 := (mem_filter.mp k).2
    obtain ⟨_,_,hx,_,e⟩ := memSpace.mp (mem_filter.mp h).1
    have e' := ((memSpace.mp (mem_filter.mp k).1).2.2).2.2
    dsimp at h1 h2
    subst y v
    have xu := congrArg Sigma.fst eq
    dsimp at xu
    subst u
    have bd := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) eq
    dsimp at bd
    subst d
    rw [← add_mul] at e e'
    have := Nat.eq_of_mul_eq_mul_right hx (e.trans e'.symm)
    simp [show a = c by omega]
  · rintro ⟨t,i⟩ h
    obtain ⟨hd,_,hi,lt⟩ := memSplits.mp h
    have tp := Nat.pos_of_dvd_of_pos hd hn
    refine ⟨(n/t-i,i,t,t),mem_filter.mpr ⟨memSpace.mpr ⟨by omega,hi,tp,tp,?_⟩,rfl⟩,rfl⟩
    rw [← add_mul, Nat.sub_add_cancel lt.le,Nat.div_mul_cancel hd]
  · rintro ⟨a,b,x,y⟩ h
    obtain ⟨_,_,hx,_,e⟩ := memSpace.mp (mem_filter.mp h).1
    have eq := (mem_filter.mp h).2
    dsimp at eq
    subst y n
    simp only [F,← add_mul,Nat.mul_div_cancel _ hx,Nat.cast_add,Nat.cast_mul]
    ring

theorem moments (d : ℕ) :
    ∑ i ∈ Ico 1 d, ((d : ℤ)^2 - 6*d*(i : ℤ) + 6*(i : ℤ)^2) =
      -(d : ℤ) * (d - 1 : ℤ) := by
  have h (n : ℕ) : ∑ i ∈ range n, (i : ℤ) = (n : ℤ)*(n-1 : ℤ)/2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      push_cast
      rw [show ((n:ℤ)+1)*((n:ℤ)+1-1) = n*(n-1 : ℤ)+2*n by ring]
      omega
  have h' (n : ℕ) : 6 * ∑ i ∈ range n, (i : ℤ)^2 = (n : ℤ)*(n-1 : ℤ)*(2*n-1 : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih]
      push_cast
      ring
  cases d with
  | zero => simp
  | succ n =>
    have r (f : ℕ → ℤ) : ∑ i ∈ Ico 1 (n+1), f i = ∑ i ∈ range (n+1), f i - f 0 := by
      rw [show range (n+1) = insert 0 (Ico 1 (n+1)) by ext; simp; omega,
        sum_insert (by simp)]
      ring
    rw [r, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, h, h']
    have even : (n+1 : ℤ)*((n+1:ℤ)-1) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one (n : ℤ) with h | h
      · simp [Int.mul_emod,h]
      · simp [Int.mul_emod,h]
        omega
    push_cast
    rw [show 6*((n:ℤ)+1)*(((n:ℤ)+1)*((n:ℤ)+1-1)/2) =
      3*((n:ℤ)+1)*(((n:ℤ)+1)*((n:ℤ)+1-1)) by
        rw [show 6*((n:ℤ)+1) = 3*((n:ℤ)+1)*2 by ring, mul_assoc,Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero even)]]
    ring

theorem boundary (n : ℕ) (hn : 0 < n) :
    ∑ q ∈ space n, target n q = (n : ℤ)^2 * ((n : ℤ)-1) * sig n := by
  rw [cancel,ds n hn,es n hn]
  let f := fun d : ℕ => (n : ℤ)^2 * (-(d : ℤ) * (d-1 : ℤ))
  have h : ∑ t ∈ n.divisors, ∑ i ∈ Ico 1 (n/t),
        (n : ℤ)^2 * ((n/t : ℕ)^2 - 6*(n/t : ℕ)*(i : ℤ) + 6*(i : ℤ)^2) =
      ∑ d ∈ n.divisors, f d := by
    have invol (t : ℕ) (ht : t ∈ n.divisors) : n/(n/t) = t := by
      have hd := Nat.dvd_of_mem_divisors ht
      have hp : 0 < n/t := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
      conv_lhs => lhs; rw [← Nat.mul_div_cancel' hd]
      exact Nat.mul_div_cancel _ hp
    refine sum_bij (fun t _ => n/t) ?_ ?_ ?_ ?_
    · intro t ht
      exact Nat.mem_divisors.mpr ⟨⟨t,(Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ht)).symm⟩,hn.ne'⟩
    · intro t ht u hu e
      rw [← invol t ht, ← invol u hu,e]
    · intro t ht
      exact ⟨n/t,Nat.mem_divisors.mpr ⟨⟨t,(Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ht)).symm⟩,hn.ne'⟩,
        invol t ht⟩
    · intro t ht
      rw [← mul_sum, moments]
  rw [h,← sum_sub_distrib,sig,mul_sum]
  apply sum_congr rfl
  intro d hd
  have hdiv := Nat.dvd_of_mem_divisors hd
  have dp := Nat.pos_of_dvd_of_pos hdiv hn
  have tp : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hdiv) dp
  have eq : (d : ℤ) * (n/d : ℕ) = n := by exact_mod_cast Nat.mul_div_cancel' hdiv
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub tp, Nat.cast_one]
  unfold f
  linear_combination (n : ℤ)^2 * d * eq

def pairs (n : ℕ) := (Ico 1 n).sigma fun k => k.divisors ×ˢ (n-k).divisors

def w (n : ℕ) (q : Quad) : ℤ :=
  (3*(n : ℤ)^2 - 10*((q.1 : ℤ)*q.2.2.1)^2) * q.1 * q.2.1

theorem expand (n : ℕ) :
    ∑ q ∈ space n, w n q =
      ∑ k ∈ Ico 1 n, (3*(n : ℤ)^2-10*(k : ℤ)^2)*sig k*sig (n-k) := by
  have h : ∑ q ∈ space n, w n q =
      ∑ p ∈ pairs n, (3*(n : ℤ)^2-10*(p.1 : ℤ)^2)*p.2.1*p.2.2 := by
    refine sum_bij (fun q _ => ⟨q.1*q.2.2.1,q.1,q.2.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨a,b,x,y⟩ h
      obtain ⟨ha,hb,hx,hy,e⟩ := memSpace.mp h
      have u := Nat.mul_pos ha hx
      have v := Nat.mul_pos hb hy
      have eq : n-a*x = b*y := by omega
      refine mem_sigma.mpr ⟨mem_Ico.mpr ⟨u,by change a*x < n; omega⟩,mem_product.mpr ⟨
        Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,u.ne'⟩,?_⟩⟩
      change b ∈ (n-a*x).divisors
      rw [eq]
      exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,v.ne'⟩
    · rintro ⟨a,b,x,y⟩ h ⟨c,d,u,v⟩ k eq
      obtain ⟨ha,hb,_,_,e⟩ := memSpace.mp h
      have e' := ((memSpace.mp k).2.2).2.2
      have ax := congrArg Sigma.fst eq
      have ab := congrArg (fun p : Σ _ : ℕ, ℕ × ℕ => p.2) eq
      dsimp at ax ab
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ab
      have hx := Nat.eq_of_mul_eq_mul_left ha ax
      subst u
      have hy := Nat.eq_of_mul_eq_mul_left hb (show b*y = b*v by omega)
      simp [hy]
    · rintro ⟨k,a,b⟩ h
      obtain ⟨hk,hab⟩ := mem_sigma.mp h
      obtain ⟨lo,hi⟩ := mem_Ico.mp hk
      obtain ⟨da,db⟩ := mem_product.mp hab
      obtain ⟨x,ex⟩ := Nat.dvd_of_mem_divisors da
      obtain ⟨y,ey⟩ := Nat.dvd_of_mem_divisors db
      change 1 ≤ k at lo
      change k < n at hi
      change k = a*x at ex
      change n-k = b*y at ey
      have ha : 0 < a*x := by omega
      have hb : 0 < b*y := by omega
      refine ⟨(a,b,x,y),memSpace.mpr ⟨Nat.pos_of_mul_pos_right ha,Nat.pos_of_mul_pos_right hb,
        Nat.pos_of_mul_pos_left ha,Nat.pos_of_mul_pos_left hb,by omega⟩,?_⟩
      simp [ex]
    · rintro ⟨a,b,x,y⟩ _
      simp [w]
  rw [h,pairs,sum_sigma]
  apply sum_congr rfl
  intro k _
  rw [sum_product]
  simp only [sig, sum_mul, mul_sum]
  rw [sum_comm]

theorem recurrence (n : ℕ) (hn : 0 < n) :
    (n : ℤ)^2 * ((n : ℤ)-1) * sig n =
      6 * ∑ k ∈ Ico 1 n, (3*(n : ℤ)^2-10*(k : ℤ)^2)*sig k*sig (n-k) := by
  rw [← boundary n hn, ← expand, mul_sum]
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [two_mul, two_mul]
  conv_rhs => rhs; rw [← flipSum n (fun q => 6*w n q)]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,b,x,y⟩ _
  simp only [target,w,flipQ]
  ring

end OMA.P_mo_372258_c2

open OMA.S_mo_372258_c2 OMA.P_mo_372258_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_372258_c2.main := by
  intro n hn
  have h := recurrence n (by omega)
  refine ⟨h,?_⟩
  have h' : (n : ℤ)^2 * ((n : ℤ)-1) * sig n = 2 * ((n : ℤ)^2 * a n - b n) := by
    rw [h,a,b,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  have hp : 0 < (n : ℤ)^2 * ((n : ℤ)-1) := by
    have : 1 < (n : ℤ) := by omega
    positivity
  constructor
  · intro e
    apply mul_left_cancel₀ hp.ne'
    linear_combination h' - 2 * e
  · intro e
    rw [e] at h'
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination h'
