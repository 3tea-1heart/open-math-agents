import OMAReductions.R_oeis_a306592_R1_H2_R1_H2_R1

-- Reduction oeis-a306592.R1.H2.R1.H2.R1.H2.R1 of step oeis-a306592.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a306592_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

/- On the odd half of the dyadic block, C counts quadruples of the
   first four terms. Try three consecutive fifth values in each round,
   in the order of the nonzero indices 1, -1, 2, -2, ... . Thus R counts
   all hits in a round with multiplicity. Natural subtraction in w clips
   each previous count at ten. A round with ten or more hits gives zero
   weight in later rounds.

   H1 asks for a weighted mean of at least 7/2. H2 bounds the weighted
   mean square deviation from six by 14. They are aggregate estimates,
   allowing many zeros in each individual round. -/
def H1 : Prop :=
  ∀ k : ℕ, 25 ≤ k →
    let B : ℕ := 2^k
    let S := (Ico B (2*B)).filter (fun n => n%2 = 1)
    let P := (range (2*B)).filter (fun u => IsSquare (24*u+1))
    let C := fun m : ℕ =>
      ((P ×ˢ P ×ˢ P ×ˢ P).filter (fun a =>
        a.1^2 + 2*a.2.1^2 + 3*a.2.2.1^2 + 4*a.2.2.2^2 = m)).card
    let z := fun h : ℕ =>
      let t := h/2+1
      if h%2=0 then t*(3*t-1)/2 else t*(3*t+1)/2
    let R := fun j n : ℕ =>
      C (n-5*(z (3*j))^2) + C (n-5*(z (3*j+1))^2) + C (n-5*(z (3*j+2))^2)
    let w := fun j n => ∏ i ∈ range j, (10-R i n)^2
    ∀ j < k, 7*(∑ n ∈ S, w j n) ≤ 2*(∑ n ∈ S, w j n * R j n)

def H2 : Prop :=
  ∀ k : ℕ, 25 ≤ k →
    let B : ℕ := 2^k
    let S := (Ico B (2*B)).filter (fun n => n%2 = 1)
    let P := (range (2*B)).filter (fun u => IsSquare (24*u+1))
    let C := fun m : ℕ =>
      ((P ×ˢ P ×ˢ P ×ˢ P).filter (fun a =>
        a.1^2 + 2*a.2.1^2 + 3*a.2.2.1^2 + 4*a.2.2.2^2 = m)).card
    let z := fun h : ℕ =>
      let t := h/2+1
      if h%2=0 then t*(3*t-1)/2 else t*(3*t+1)/2
    let R := fun j n : ℕ =>
      C (n-5*(z (3*j))^2) + C (n-5*(z (3*j+1))^2) + C (n-5*(z (3*j+2))^2)
    let w := fun j n => ∏ i ∈ range j, (10-R i n)^2
    ∀ j < k, (∑ n ∈ S, w j n * (Nat.dist (R j n) 6)^2) ≤ 14*(∑ n ∈ S, w j n)

/- Finite certificate. Each shift of a bit mask adds c times the square
   of a value t for which 24t+1 is a square. Only soundness of the
   shifts is needed, so the searches over roots can be cut short. -/

lemma mask_union (r : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (((List.range r).map f).foldr (fun a b => a ||| b) 0).testBit i = true ↔
      ∃ j < r, (f j).testBit i = true := by
  suffices ∀ l : List ℕ, ((l.map f).foldr (fun a b => a ||| b) 0).testBit i = true ↔
      ∃ j ∈ l, (f j).testBit i = true by simpa using this (List.range r)
  intro l
  induction l with
  | nil => simp
  | cons x l ih => simp [Nat.testBit_or,ih]

lemma step_witness (N c s m : ℕ) :
    let step := fun (c s : ℕ) =>
      (((List.range 240).map fun j =>
        let r := 239-j
        let t := (r*r-1)/24
        if r*r%24 = 1 ∧ r < 72*(c+1) ∧ c*t^2 < N then s <<< (c*t^2) else 0).foldr (fun a b => a ||| b) 0)
        &&& ((1 <<< N) - 1)
    (step c s).testBit m = true →
      ∃ t : ℕ, IsSquare (24*t+1) ∧ c*t^2 ≤ m ∧ s.testBit (m-c*t^2) = true := by
  intro step bit
  unfold step at bit
  rw [Nat.testBit_and,Bool.and_eq_true] at bit
  obtain ⟨j,_,hit⟩ := (mask_union 240 _ m).mp bit.1
  let r := 239-j
  let t := (r*r-1)/24
  change (if r*r%24 = 1 ∧ r < 72*(c+1) ∧ c*t^2 < N then s <<< (c*t^2) else (0:ℕ)).testBit m = true at hit
  split at hit
  · rename_i h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
    refine ⟨t, ⟨r,?_⟩,hit.1,hit.2⟩
    unfold t
    omega
  simp at hit

lemma cert_sound (N n : ℕ) (lo : n < N)
    (cert :
      let step := fun (c s : ℕ) =>
        (((List.range 240).map fun j =>
          let r := 239-j
          let t := (r*r-1)/24
          if r*r%24 = 1 ∧ r < 72*(c+1) ∧ c*t^2 < N then s <<< (c*t^2) else 0).foldr (fun a b => a ||| b) 0)
          &&& ((1 <<< N) - 1)
      step 5 (step 4 (step 3 (step 2 (step 1 1)))) = (1 <<< N) - 1) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧
      IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  let step := fun (c s : ℕ) =>
    (((List.range 240).map fun j =>
      let r := 239-j
      let t := (r*r-1)/24
      if r*r%24 = 1 ∧ r < 72*(c+1) ∧ c*t^2 < N then s <<< (c*t^2) else 0).foldr (fun a b => a ||| b) 0)
      &&& ((1 <<< N) - 1)
  let U := step 1 1
  let V := step 2 U
  let X := step 3 V
  let Y := step 4 X
  have hit : (step 5 Y).testBit n = true := by
    change step 5 Y = _ at cert
    rw [cert, Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact lo
  obtain ⟨z,hz,lz,by'⟩ := step_witness N 5 Y n hit
  obtain ⟨y,hy,ly,bx⟩ := step_witness N 4 X _ by'
  obtain ⟨x,hx,lx,bv⟩ := step_witness N 3 V _ bx
  obtain ⟨v,hv,lv,bu⟩ := step_witness N 2 U _ bv
  obtain ⟨u,hu,lu,b⟩ := step_witness N 1 1 _ bu
  refine ⟨u,v,x,y,z,hu,hv,hx,hy,hz,?_⟩
  rw [show (1:ℕ)=2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq] at b
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
lemma verified_bits :
    let N : ℕ := 33554432
    let step := fun (c s : ℕ) =>
      (((List.range 240).map fun j =>
        let r := 239-j
        let t := (r*r-1)/24
        if r*r%24 = 1 ∧ r < 72*(c+1) ∧ c*t^2 < N then s <<< (c*t^2) else 0).foldr (fun a b => a ||| b) 0)
        &&& ((1 <<< N) - 1)
    step 5 (step 4 (step 3 (step 2 (step 1 1)))) = (1 <<< N) - 1 := by
  decide +kernel

lemma verified_interval (n : ℕ) (hn : n < 33554432) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧
      IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n :=
  cert_sound 33554432 n hn verified_bits

/- Transfer of the two moment bounds. The pointwise inequality makes
   total weight grow by a factor of at most 50 per round. A single
   integer with no hit grows by a factor of 100 per round. -/

lemma pointwise (t : ℕ) : (10-t)^2 + 8*t ≤ (Nat.dist t 6)^2 + 64 := by
  by_cases h : t ≤ 6
  · rw [Nat.dist_eq_sub_of_le h]
    nlinarith [Nat.sub_add_cancel h, Nat.sub_add_cancel (show t ≤ 10 by omega)]
  rw [Nat.dist_eq_sub_of_le_right (show 6 ≤ t by omega)]
  by_cases g : t ≤ 10
  · nlinarith [Nat.sub_add_cancel g, Nat.sub_add_cancel (show 6 ≤ t by omega)]
  rw [Nat.sub_eq_zero_of_le (show 10 ≤ t by omega)]
  nlinarith [Nat.sub_add_cancel (show 6 ≤ t by omega),
    sq_nonneg ((↑(t-6) : ℤ)-4)]

lemma mass_step (S : Finset ℕ) (w R : ℕ → ℕ)
    (avg : 7*(∑ n ∈ S, w n) ≤ 2*(∑ n ∈ S, w n * R n))
    (var : (∑ n ∈ S, w n * (Nat.dist (R n) 6)^2) ≤ 14*(∑ n ∈ S, w n)) :
    (∑ n ∈ S, w n * (10-R n)^2) ≤ 50*(∑ n ∈ S, w n) := by
  have h : (∑ n ∈ S, w n * (10-R n)^2) + 8*(∑ n ∈ S, w n * R n) ≤
      (∑ n ∈ S, w n * (Nat.dist (R n) 6)^2) + 64*(∑ n ∈ S, w n) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have p := Nat.mul_le_mul_left (w n) (pointwise (R n))
    linarith only [p]
  omega

lemma mass_bound (S : Finset ℕ) (R w : ℕ → ℕ → ℕ) (k : ℕ)
    (zero : ∀ n, w 0 n = 1)
    (step : ∀ j n, w (j+1) n = w j n * (10-R j n)^2)
    (avg : ∀ j < k, 7*(∑ n ∈ S, w j n) ≤ 2*(∑ n ∈ S, w j n * R j n))
    (var : ∀ j < k, (∑ n ∈ S, w j n * (Nat.dist (R j n) 6)^2) ≤ 14*(∑ n ∈ S, w j n)) :
    (∑ n ∈ S, w k n) ≤ 50^k*S.card := by
  induction k with
  | zero => simp [zero]
  | succ k ih =>
    have before := ih (fun j hj => avg j (by omega)) (fun j hj => var j (by omega))
    simp_rw [step]
    refine (mass_step S (w k) (R k) (avg k (by omega)) (var k (by omega))).trans ?_
    rw [pow_succ]
    linarith only [before]

lemma positive_round (S : Finset ℕ) (R : ℕ → ℕ → ℕ) (k : ℕ) (size : S.card < 2^k) :
    let w := fun j n => ∏ i ∈ range j, (10-R i n)^2
    (∀ j < k, 7*(∑ n ∈ S, w j n) ≤ 2*(∑ n ∈ S, w j n * R j n)) →
    (∀ j < k, (∑ n ∈ S, w j n * (Nat.dist (R j n) 6)^2) ≤ 14*(∑ n ∈ S, w j n)) →
    ∀ n ∈ S, ¬ ∀ j < k, R j n = 0 := by
  intro w avg var n hn h
  have mass := mass_bound S R w k (by simp [w]) (by
    intro j t
    exact Finset.prod_range_succ _ _) avg var
  have full : w k n = 50^k * 2^k := by
    rw [← mul_pow]
    calc
      _ = ∏ _i ∈ range k, (50*2:ℕ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [h i (Finset.mem_range.mp hi)]
        decide
      _ = _ := by simp
  have one : w k n ≤ ∑ t ∈ S, w k t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn
  rw [full] at one
  exact (not_lt_of_ge (one.trans mass)) (Nat.mul_lt_mul_of_pos_left size (by positivity))

/- Both signs give admissible fifth values. Their weighted squares
   lie below the left end of the block. All subtractions used to
   extract a representation are therefore exact. -/

lemma pair_square (j : ℕ) :
    IsSquare (24*((j+1)*(3*(j+1)-1)/2)+1) ∧
    IsSquare (24*((j+1)*(3*(j+1)+1)/2)+1) := by
  rw [show 3*(j+1)-1 = 3*j+2 by omega]
  have e (b : ℕ) (hb : b%2 = j%2) : ((j+1)*b)%2=0 := by
    rw [Nat.mul_mod,hb]
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · rw [h,mul_zero]; decide
    · rw [show (j+1)%2=0 by omega,zero_mul]; decide
  refine ⟨⟨6*j+5, ?_⟩, ⟨6*(j+1)+1, ?_⟩⟩
  · have he := e (3*j+2) (by omega)
    have heq : (6*j+5)*(6*j+5)=12*((j+1)*(3*j+2))+1 := by ring
    omega
  · have he := e (3*(j+1)+1) (by omega)
    have heq : (6*(j+1)+1)*(6*(j+1)+1)=12*((j+1)*(3*(j+1)+1))+1 := by ring
    omega

lemma polynomial_le (k : ℕ) (hk : 25 ≤ k) : 80*k^4 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have growth := Nat.pow_le_pow_left (show 8*(k+1) ≤ 9*k by omega) 4
    rw [mul_pow, mul_pow] at growth
    rw [pow_succ (2:ℕ)]
    linarith only [growth,ih,Nat.zero_le (k^4)]

lemma shift_ok (k : ℕ) (hk : 25 ≤ k) (h : ℕ) (hh : h < 3*k) :
    let z := fun h : ℕ =>
      let t := h/2+1
      if h%2=0 then t*(3*t-1)/2 else t*(3*t+1)/2
    IsSquare (24*z h+1) ∧ 5*(z h)^2 ≤ 2^k := by
  intro z
  obtain ⟨left,right⟩ := pair_square (h/2)
  have bound (b : ℕ) (hb : b ≤ 5*k) : 5*((h/2+1)*b/2)^2 ≤ 2^k := by
    have e := Nat.mul_le_mul (show 5*(h/2+1) ≤ 8*k by omega) hb
    rw [mul_assoc,show 8*k*(5*k) = 40*k^2 by ring] at e
    have small := Nat.pow_le_pow_left (show (h/2+1)*b/2 ≤ 4*k^2 by omega) 2
    exact (Nat.mul_le_mul_left 5 small).trans (by
      rw [show 5*(4*k^2)^2=80*k^4 by ring]
      exact polynomial_le k hk)
  unfold z
  dsimp only
  split
  · exact ⟨left,bound _ (by omega)⟩
  · exact ⟨right,bound _ (by omega)⟩

lemma from_four (B n z : ℕ) (hz : IsSquare (24*z+1)) (le : 5*z^2 ≤ n) :
    let P := (range (2*B)).filter (fun u => IsSquare (24*u+1))
    let C := fun m : ℕ =>
      ((P ×ˢ P ×ˢ P ×ˢ P).filter (fun a =>
        a.1^2 + 2*a.2.1^2 + 3*a.2.2.1^2 + 4*a.2.2.2^2 = m)).card
    0 < C (n-5*z^2) →
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧
      IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  intro P C pos
  obtain ⟨⟨u,v,x,y⟩,hw⟩ := Finset.card_pos.mp pos
  simp only [Finset.mem_filter,Finset.mem_product] at hw
  obtain ⟨⟨hu,hv,hx,hy⟩,eq⟩ := hw
  exact ⟨u,v,x,y,z,(mem_filter.mp hu).2,(mem_filter.mp hv).2,
    (mem_filter.mp hx).2,(mem_filter.mp hy).2,hz,by omega⟩

lemma block (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 25 ≤ k) (n : ℕ)
    (hl : 2^k ≤ n) (hr : n < 2*2^k) (odd : n%2 = 1) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧
      IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  let B : ℕ := 2^k
  let S := (Ico B (2*B)).filter (fun n => n%2 = 1)
  let P := (range (2*B)).filter (fun u => IsSquare (24*u+1))
  let C := fun m : ℕ =>
    ((P ×ˢ P ×ˢ P ×ˢ P).filter (fun a =>
      a.1^2 + 2*a.2.1^2 + 3*a.2.2.1^2 + 4*a.2.2.2^2 = m)).card
  let z := fun h : ℕ =>
    let t := h/2+1
    if h%2=0 then t*(3*t-1)/2 else t*(3*t+1)/2
  let R := fun j n : ℕ =>
    C (n-5*(z (3*j))^2) + C (n-5*(z (3*j+1))^2) + C (n-5*(z (3*j+2))^2)
  have hn : n ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hr⟩,odd⟩
  have size : S.card < 2^k := by
    have pos : 0 < B := by unfold B; positivity
    have even : B%2=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : k ≠ 0))
    have proper : S ⊂ Ico B (2*B) := by
      refine ⟨filter_subset _ _, fun incl => ?_⟩
      have hb : B ∈ S := incl (mem_Ico.mpr ⟨le_rfl,by omega⟩)
      have := (mem_filter.mp hb).2
      omega
    have smaller := Finset.card_lt_card proper
    rw [Nat.card_Ico] at smaller
    change S.card < B
    omega
  by_contra miss
  have gap (h : ℕ) (hh : h < 3*k) : C (n-5*(z h)^2) = 0 := by
    obtain ⟨hz,hb⟩ := shift_ok k hk h hh
    by_contra nonzero
    exact miss (from_four B n (z h) hz (hb.trans hl) (Nat.zero_lt_of_ne_zero nonzero))
  apply positive_round S R k size (h₁ k hk) (h₂ k hk) n hn
  intro j hj
  unfold R
  rw [gap (3*j) (by omega),gap (3*j+1) (by omega),gap (3*j+2) (by omega)]

theorem main : H1 → H2 → OMA.R_oeis_a306592_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn odd
  by_cases small : n < 33554432
  · exact verified_interval n small
  have nz : n ≠ 0 := by omega
  have hk : 25 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) nz).mpr (by norm_num; omega)
  have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ, mul_comm] at upper
  exact block h₁ h₂ _ hk n (Nat.pow_log_le_self 2 nz) upper odd

end OMA.R_oeis_a306592_R1_H2_R1_H2_R1_H2_R1
