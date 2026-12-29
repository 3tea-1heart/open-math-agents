import OMAStatements.S_oeis_a247284

-- Source: https://oeis.org/A247284
-- Credit: Sudharsan Rajendiran

open OMA.S_oeis_a247284 PowerSeries Finset

private noncomputable abbrev q := A003961

private lemma mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : q (a*b) = q a * q b := by
  unfold q A003961
  rw [Nat.factorization_mul ha.ne' hb.ne',
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private lemma prime {p : ℕ} (h : p.Prime) : q p = nextPrime p := by
  simp [q,A003961,h.factorization]

private lemma pair (p b : ℕ) (h : p.Prime ∧ b.Prime ∧ p < b ∧ ∀ i : Fin b, p < i.val → ¬i.val.Prime) :
    q p = b := by
  rw [prime h.1,nextPrime]
  let S := {r : ℕ | r.Prime ∧ p < r}
  have u : b ∈ S := ⟨h.2.1,h.2.2.1⟩
  have k : (sInf S).Prime ∧ p < sInf S := Nat.sInf_mem (show S.Nonempty from ⟨b,u⟩)
  exact le_antisymm (Nat.sInf_le u) (le_of_not_gt fun w => h.2.2.2 ⟨_,w⟩ k.2 k.1)

private lemma one : q 1 = 1 := by simp [q,A003961]
private lemma two : q 2 = 3 := pair 2 3 (by decide)
private lemma three : q 3 = 5 := pair 3 5 (by decide)
private lemma five : q 5 = 7 := pair 5 7 (by decide)
private lemma seven : q 7 = 11 := pair 7 11 (by decide)
private lemma twice {a : ℕ} (h : 0 < a) : q (2*a) = 3*q a := by rw [mul (by decide) h,two]
private lemma eight : q 8 = 27 := by
  rw [show 8 = 2*(2*2) by decide,twice (by decide),twice (by decide),two]
private lemma nine : q 9 = 25 := by rw [show 9=3*3 by decide,mul (by decide) (by decide),three]

-- Above 16, doubling the witness for the half-sized problem more
-- than offsets Bertrand's upper bound for the next prime.
private lemma large (n : ℕ) (hn : 16 < n) : ∃ b, 0 < b ∧ b < n ∧ 54*n ≤ 25*q b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 32
    · refine ⟨16,by decide,hn,?_⟩
      rw [show 16=2*8 by decide,twice (by decide),eight]
      omega
    obtain ⟨b,hb,u,v⟩ := ih ((n+1)/2) (by omega) (by omega)
    exact ⟨2*b,by omega,by omega,by rw [twice hb]; omega⟩

private lemma improve (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) :
    ∃ b, 0 < b ∧ b < p ∧ 27*q p ≤ 25*q b := by
  have t : q p ≤ 2*p := by
    obtain ⟨r,hr,w,v⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
    rw [prime hp,nextPrime]
    exact (Nat.sInf_le (s:={k : ℕ | k.Prime ∧ p < k}) (show r ∈ _ from ⟨hr,w⟩)).trans v
  by_cases l : 16 < p
  · obtain ⟨b,r,u,v⟩ := large p l
    exact ⟨b,r,u,by omega⟩
  interval_cases p <;> norm_num at hp
  · exact ⟨4,by decide,by decide,by rw [five,show 4=2*2 by decide,twice (by decide),two]; decide⟩
  · exact ⟨6,by decide,by decide,by rw [seven,show 6=2*3 by decide,twice (by decide),three]; decide⟩
  · exact ⟨8,by decide,by decide,by rw [eight]; omega⟩
  · exact ⟨8,by decide,by decide,by rw [eight,pair 13 17 (by decide)]; decide⟩

-- Candidate record positions, in increasing order.
private def r : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k+3 => 2*r (k+1)

private lemma grow (i : ℕ) : r (i+3)=2*r (i+1) := rfl

private lemma growth (i : ℕ) :
    0 < r i ∧ 9*r i < 8*r (i+1) ∧ q (r i)+2 ≤ q (r (i+1)) ∧ q (r i)%2 = 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp [r,one,two]
    | 1 => simp [r,two,three]
    | 2 =>
      change 0 < 3 ∧ 9*3 < 8*4 ∧ q 3+2 ≤ q (2*2) ∧ q 3%2 = 1
      rw [twice (by decide),three,two]
      decide
    | i+3 =>
      obtain ⟨a,b,c,d⟩ := ih (i+1) (by omega)
      rw [grow i,grow (i+1),twice a,twice (show 0 < r (i+1+1) by omega)]
      omega

private lemma inc : StrictMono r :=
  strictMono_nat_of_lt_succ fun i => by have := growth i; omega

private lemma strict : StrictMono (fun i => f (r i)) :=
  strictMono_nat_of_lt_succ fun i => by
    change (q (r i)+1)/2 < (q (r (i+1))+1)/2
    have := growth i
    omega

-- Every non-record admits a smaller argument improving its value
-- by at least 27/25. This factor is sharp by replacing 9 with 8.
private lemma reduce (n : ℕ) (hn : 0 < n) :
    n ∈ Set.range r ∨ ∃ b, 0 < b ∧ b < n ∧ 27*q n ≤ 25*q b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have lift (p : ℕ) (hp : 0 < p) (hd : p ∣ n)
        (u : ∃ b, 0 < b ∧ b < p ∧ 27*q p ≤ 25*q b) :
        ∃ b, 0 < b ∧ b < n ∧ 27*q n ≤ 25*q b := by
      obtain ⟨b,hb,l,v⟩ := u
      obtain ⟨k,rfl⟩ := hd
      have t := Nat.pos_of_mul_pos_left hn
      refine ⟨b*k,Nat.mul_pos hb t,Nat.mul_lt_mul_of_pos_right l t,?_⟩
      rw [mul hb t,mul hp t,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul_right _ v
    by_cases h : 2 ∣ n
    · obtain ⟨m,rfl⟩ := h
      rcases ih m (by omega) (by omega) with ⟨i,rfl⟩|⟨b,hb,l,v⟩
      · left
        cases i with
        | zero => exact ⟨1,rfl⟩
        | succ i => exact ⟨i+3,rfl⟩
      · right
        exact ⟨2*b,by omega,by omega,by rw [twice hb,twice (by omega)]; omega⟩
    by_cases h9 : 9 ∣ n
    · exact .inr (lift 9 (by decide) h9 ⟨8,by decide,by decide,by rw [nine,eight]⟩)
    by_cases u : n=1 ∨ n=3
    · left
      rcases u with h|h
      · exact ⟨0,h.symm⟩
      exact ⟨2,h.symm⟩
    obtain ⟨m,hm,e⟩ : ∃ m, 2 ≤ m ∧ m ∣ n ∧ ¬3 ∣ m := by
      by_cases t : 3 ∣ n
      · exact ⟨n/3,by omega,by exact ⟨3,by omega⟩,by omega⟩
      exact ⟨n,by omega,dvd_refl _,t⟩
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have b : 5 ≤ p := by
      by_contra! k
      interval_cases p <;> norm_num at hp
      · exact h (d.trans e.1)
      exact e.2 d
    exact .inr (lift p hp.pos (d.trans e.1) (improve p hp b))

private lemma best (n : ℕ) (hn : 0 < n) : ∃ i, r i ≤ n ∧ q n ≤ q (r i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases reduce n hn with ⟨i,rfl⟩|⟨b,hb,t,w⟩
    · exact ⟨i,le_rfl,le_rfl⟩
    obtain ⟨i,u,v⟩ := ih b t hb
    exact ⟨i,by omega,by omega⟩

private lemma enumerate {P : ℕ → Prop} {g : ℕ → ℕ} (h : StrictMono g)
    (e : ∀ n, P n ↔ n ∈ Set.range g) : Nat.nth P = g := by
  have r : Set.ofPred P = Set.range g := Set.ext e
  have i : (Set.ofPred P).Infinite := by rw [r]; exact Set.infinite_range_of_injective h.injective
  exact ((Nat.nth_strictMono i).range_inj h).mp ((Nat.range_nth_of_infinite i).trans r)

private lemma records : recPos = r := by
  apply enumerate inc
  have aux (n : ℕ) (hn : 1 ≤ n) : ∃ i,r i ≤ n ∧ f n ≤ f (r i) := by
    obtain ⟨i,u,v⟩ := best n hn
    exact ⟨i,u,by change (q n+1)/2 ≤ (q (r i)+1)/2; omega⟩
  intro n
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨i,u,v⟩ := aux n hn
    exact ⟨i,u.eq_or_lt.resolve_right fun t => (h _ (growth i).1 t).not_ge v⟩
  · rintro ⟨i,rfl⟩
    refine ⟨(growth i).1,fun j hj lt => ?_⟩
    obtain ⟨k,u,v⟩ := aux j hj
    exact lt_of_le_of_lt v (strict (inc.lt_iff_lt.mp (u.trans_lt lt)))

private lemma gap (n : ℕ) : a (n+1) = (Ioo (r (n+3)) (r (n+4))).sup f := by
  have t : Nat.nth HasGap = fun k => k+3 := by
    apply enumerate (strictMono_nat_of_lt_succ fun i => by omega)
    intro i
    rw [HasGap,records]
    match i with
    | 0 | 1 | 2 => simp [r,Set.mem_range]
    | i+3 =>
      rw [grow i,grow (i+1)]
      have := inc (show i+1 < i+1+1 by omega)
      exact iff_of_true (by omega) ⟨i,rfl⟩
  simp only [a,Nat.add_sub_cancel,t,records]

private lemma start : a 1 = 4 ∧ a 2 = 6 ∧ a 3 = 13 ∧ a 4 = 18 := by
  have val (i : ℕ) (hi : i < 4) :
      a (i+1) = [4,6,13,18][i]?.getD 0 := by
    rw [gap]
    let m := [5,7,9,15][i]?.getD 0
    have hm : m ∈ Ioo (r (i+3)) (r (i+4)) := by unfold m; interval_cases i <;> decide
    have lo := le_sup (f:=f) hm
    have t : q 10 = 21 := by rw [show 10=2*5 by decide,twice (by decide),five]
    have u : q 14 = 33 := by rw [show 14=2*7 by decide,twice (by decide),seven]
    have v : q 15 = 35 := by rw [show 15=3*5 by decide,mul (by decide) (by decide),three,five]
    have eq (x) : f x = (q x+1)/2 := rfl
    apply le_antisymm
    · refine Finset.sup_le fun j hj => ?_
      obtain ⟨h1,h2⟩ := mem_Ioo.mp hj
      interval_cases i <;> norm_num [r] at h1 h2 ⊢ <;> interval_cases j <;>
        norm_num [eq,t,u,v,five,seven,nine,pair 11 13 (by decide),pair 13 17 (by decide)]
    · refine le_trans ?_ lo
      unfold m
      interval_cases i <;> norm_num [eq,five,seven,nine,v]
  exact ⟨val 0 (by decide),val 1 (by decide),val 2 (by decide),val 3 (by decide)⟩

-- Once the left record is divisible by 8, multiplying it by 9/8
-- stays in the gap and attains the upper bound from reduce.
private lemma value (k : ℕ) : a (k+5) = (25*q (r (k+1))+1)/2 := by
  have stretch (i : ℕ) : r (i+7) = 8*r (i+1) := by
    rw [grow (i+4),grow (i+2),grow i]
    ring
  rw [gap (k+4)]
  have lo := (growth (k+1)).1
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    obtain ⟨s,t⟩ := mem_Ioo.mp hm
    rcases reduce m (by omega) with ⟨i,rfl⟩|⟨b,hb,l,v⟩
    · have := inc.lt_iff_lt.mp s
      have := inc.lt_iff_lt.mp t
      omega
    obtain ⟨i,u,w⟩ := best b hb
    have mono : StrictMono (fun i => q (r i)) :=
      strictMono_nat_of_lt_succ fun i => by have := growth i; omega
    have hi : i ≤ k+7 := Nat.le_of_lt_succ (inc.lt_iff_lt.mp (u.trans_lt (l.trans t)))
    have z : q (r i) ≤ q (r (k+7)) := mono.monotone hi
    rw [stretch,mul (by decide) lo,eight] at z
    change (q m+1)/2 ≤ _
    omega
  · have h : 9*r (k+1) ∈ Ioo (r (k+7)) (r (k+8)) := by
      rw [mem_Ioo,stretch k,stretch (k+1)]
      exact ⟨by omega,(growth (k+1)).2.1⟩
    have e : f (9*r (k+1)) = (25*q (r (k+1))+1)/2 := by
      change (q (9*r (k+1))+1)/2 = _
      rw [mul (by decide) lo,nine]
    exact e ▸ le_sup (f:=f) h

theorem OMA.solution : type_of% @OMA.S_oeis_a247284.main := by
  have shift (i : ℕ) (h : 5 ≤ i) : (a (i+2) : ℤ) = 3*a i - 1 := by
    obtain ⟨k,rfl⟩ : ∃ k,i=k+5 := ⟨i-5,by omega⟩
    rw [value (k+2),value k,grow k,twice (growth (k+1)).1]
    have := (growth (k+1)).2.2.2
    omega
  have recn (n : ℕ) (hn : 7 < n) :
      (a n : ℤ) = a (n-1)+3*a (n-2)-3*a (n-3) := by
    have t := shift (n-2) (by omega)
    have u := shift (n-3) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at t
    rw [show n-3+2=n-1 by omega] at u
    omega
  refine ⟨recn,?_⟩
  obtain ⟨p,b,c,d⟩ := start
  have e : a 5=38 := by rw [value 0,show r (0+1)=2 by rfl,two]
  have g : a 6=63 := by rw [value 1,show r (1+1)=3 by rfl,three]
  have l : a 7=113 := by have y : (a 7:ℤ) = 3*a 5-1 := shift 5 (by decide); omega
  rw [show ((X-1)*(3*X^2-1) : ℚ⟦X⟧) = 1-X^1-3*X^2+3*X^3 by ring,
    show (X*(-10*X^6+10*X^5-X^4-X^3-5*X^2+2*X+4) : ℚ⟦X⟧) =
      4*X^1+2*X^2-5*X^3-X^4-X^5+10*X^6-10*X^7 by ring]
  ext n
  simp only [mul_add,mul_sub,mul_one,← mul_assoc,map_add,map_sub,← map_ofNat (C : ℚ →+* _),
    coeff_mul_X_pow',coeff_mul_C,coeff_mk,coeff_C,coeff_X_pow]
  by_cases h : n < 8
  · interval_cases n <;> norm_num [p,b,c,d,e,g,l]
  · simp (disch := omega) only [if_pos,if_neg]
    have w := recn n (by omega)
    qify at w
    linarith
