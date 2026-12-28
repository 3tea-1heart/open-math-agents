import OMAReductions.R_oeis_a257534_R2_H1_R1
import Mathlib

/- Extend the two-ended certificate from PR #248930 to lengths 21 through 24.
The suffix recursion and interval proof are adapted from that parent,
including Deldor14's desk tests and diptobiswas's digit-place lemma.
The earlier sibling R1 weeds out five initial blocks. Here we start
from all nine and refine directly to ten-digit blocks.
-/
namespace OMA.R_oeis_a257534_R2_H1_R1_H2_R2
open OMA.S_oeis_a257534 OMA.R_oeis_a257534_R2

private theorem digit_formula (r d j : ℕ) :
    (r+10^(j+1)*d)^2/10^(j+1)%10 = ((r^2/10^(j+1))%10+2*(r%10)*d)%10 := by
  let M := 10^(j+1)
  have hp : 0<M := by positivity
  change (r+M*d)^2/M%10 = (r^2/M%10+2*(r%10)*d)%10
  rw [show (r+M*d)^2=r^2+(2*r*d+M*d^2)*M by ring,Nat.add_mul_div_right _ _ hp]
  simp [M,pow_succ,Nat.add_mod,Nat.mul_mod]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem reduce_window : (∀ n t : ℕ, 10^24 ≤ n →
    n/10^t ∈ ([7467567574,7467567645,7467567646,7467567647,7467567654,7467646646,7467646647,7467646654,7467646655,7467646656,7467646666,7467646667] : List ℕ) →
    P1 n → P1 (n^2) → False) → (∀ n t : ℕ, 10^24 ≤ n →
    n/10^t ∈ ([7467767774,7467767775,7467767776,7467767777,7467774464,7467774465,7467774466,7467774477,7467774544,7467774545,7467774546,7467775744,7467775745,7467775755,7467775756,7467775757] : List ℕ) →
    P1 n → P1 (n^2) → False) → OMA.R_oeis_a257534_R2_H1_R1.H2 := by
  intro lower upper
  let ds : List ℕ := [4,5,6,7]
  let admissible (r c : ℕ) := ds.filter fun d =>
    let e := (c+2*r*d)%10
    4≤e && e≤7

  let liftDigits (j r : ℕ) :=
    (admissible (r%10) (r^2/10^(j+1)%10)).map fun d => r+10^(j+1)*d

  let suffixes : ℕ → List ℕ :=
    Nat.rec [4,6] (fun j parents => parents.flatMap (liftDigits j))

  have covers {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) (j : ℕ) (size : 10^j≤n) :
      n%10^(j+1) ∈ suffixes j := by
    induction j with
    | zero =>
      have h := (units hr hs).1
      simpa [suffixes] using h
    | succ j ih =>
      let M := 10^(j+1)
      let r := n%M
      let d := n/M%10
      have small : 10^j≤n := (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)).trans size
      have old := ih small
      have extend : n%(M*10)=r+M*d := Nat.mod_mul
      have sub : (r+M*d)^2/M%10 = n^2/M%10 := by
        rw [←extend,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
        exact congrArg (· / M) ((Nat.mod_modEq n (M*10)).pow 2)
      have g := hr.1 _ (at_place size)
      have gd : d ∈ ds := by change n/M%10∈[4,5,6,7]; simp only [List.mem_cons,List.not_mem_nil,or_false]; dsimp [M]; omega
      have v := hs.1 _ (at_place (size.trans (Nat.le_self_pow (by decide) _)))
      have eql : ((r^2/M)%10+2*(r%10)*d)%10=n^2/M%10 := (digit_formula r d j).symm.trans sub
      apply List.mem_flatMap.mpr
      refine ⟨r,old,List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨gd,?_⟩,?_⟩⟩
      · simp only [Bool.and_eq_true,decide_eq_true_eq]; rw [eql]; exact v
      · exact extend.symm

  let allowed (n : ℕ) := ∀ d ∈ Nat.digits 10 n, 4≤d ∧ d≤7
  letI (n : ℕ) : Decidable (allowed n) := by unfold allowed; infer_instance
  have keep_quotient {n : ℕ} (h : allowed n) (k : ℕ) : allowed (n/10^k) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      by_cases zero : n/10^k=0
      · simp [zero,allowed]
      · intro d hd
        apply ih d
        rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) zero]
        exact List.mem_cons_of_mem _ hd

  let possible (a h : ℕ) :=
    let low := a^2/10^h
    let high := ((a+1)^2-1)/10^h
    (List.range (high+1-low)).any fun i => decide (allowed (low+i))

  have square_possible (n k h : ℕ) (g : allowed (n^2)) : possible (n/10^k) h = true := by
    let T := 10^k
    let a := n/T
    let X := n^2/T^2
    have tpos : 0<T := by positivity
    have lo : a*T ≤ n := Nat.div_mul_le_self n T
    have hi : n < (a+1)*T := by simpa [a,Nat.mul_comm] using Nat.lt_mul_div_succ n tpos
    have xl : a^2≤X := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa only [←mul_pow] using Nat.pow_le_pow_left lo 2)
    have xh : X<(a+1)^2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa only [←mul_pow] using Nat.pow_lt_pow_left hi (by decide : (2:ℕ)≠0))
    have lower : a^2/10^h ≤ X/10^h := Nat.div_le_div_right xl
    have upper : X/10^h ≤ ((a+1)^2-1)/10^h := Nat.div_le_div_right (show X≤(a+1)^2-1 by omega)
    have good : allowed (X/10^h) := by
      have H := keep_quotient (keep_quotient g (k*2)) h
      simpa only [X,T,pow_mul] using H
    change (List.range (_+1-_)).any _ = true
    apply List.any_eq_true.mpr
    refine ⟨X/10^h - a^2/10^h, List.mem_range.mpr (by dsimp only [a,T] at *; omega),?_⟩
    apply decide_eq_true
    change allowed (a^2/10^h+(X/10^h-a^2/10^h))
    rwa [Nat.add_sub_of_le lower]

  let prefixes : ℕ → List ℕ := Nat.rec [746644, 746755, 746756, 746757, 746764, 746765, 746775, 746776, 746777] (fun j parents =>
    parents.flatMap fun a => ([4,5,6,7].map fun d => 10*a+d).filter fun b => possible b (j+7))

  have coversLeading {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) (j k : ℕ) (seven : n/10^(k+j) ∈ ([746644, 746755, 746756, 746757, 746764, 746765, 746775, 746776, 746777] : List ℕ)) :
      n/10^k ∈ prefixes j := by
    induction j generalizing k with
    | zero => simpa [prefixes] using seven
    | succ j ih =>
      have step : n/10^((k+1)+j) ∈ ([746644, 746755, 746756, 746757, 746764, 746765, 746775, 746776, 746777] : List ℕ) := by simpa only [show k+1+j=k+(j+1) by omega] using seven
      have parent := ih (k+1) step
      have bound : 10^(k+(j+1)) ≤ n := by
        simpa only [one_mul] using (Nat.le_div_iff_mul_le (by positivity : 0<10^(k+(j+1)))).mp (show 1≤n/10^(k+(j+1)) by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at seven
          omega)
      have small : 10^k ≤ n := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k (j+1))).trans bound
      have digit := hr.1 _ (at_place small)
      have mem : n/10^k%10∈[4,5,6,7] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
      apply List.mem_flatMap.mpr
      refine ⟨n/10^(k+1),parent,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,?_⟩,square_possible _ _ _ hs.1⟩⟩
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      omega

  have split : prefixes 4 = ([7467567574,7467567645,7467567646,7467567647,7467567654,7467646646,7467646647,7467646654,7467646655,7467646656,7467646666,7467646667] ++ [7467767774,7467767775,7467767776,7467767777,7467774464,7467774465,7467774466,7467774477,7467774544,7467774545,7467774546,7467775744,7467775745,7467775755,7467775756,7467775757] : List ℕ) := by
    decide +kernel
  have separated : ∀ j ∈ [5,6,7,8], ∀ h ∈ prefixes j, ∀ r ∈ suffixes 9,
      let sq := (h*10^10+r)^2
      ∃ i ∈ List.range 16, 10^(10+i) ≤ sq ∧
        (sq/10^(10+i)%10 < 4 ∨ 7 < sq/10^(10+i)%10) := by
    decide +kernel

  intro n k size prior hr hs
  have bounds : 100000 ≤ n/10^k ∧ n/10^k < 1000000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
    omega
  have kl : 15 ≤ k := by
    by_contra! small
    have pow : 10^k ≤ (10:ℕ)^14 := Nat.pow_le_pow_right (by decide) (by omega)
    have h := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^k)).mp bounds.2
    omega
  by_cases wide : 10^24 ≤ n
  · have mem := coversLeading hr hs 4 (k-4) (by
      rw [Nat.sub_add_cancel (by omega : 4 ≤ k)]
      exact prior)
    rw [split] at mem
    rcases List.mem_append.mp mem with a|b
    · exact lower n _ wide a hr hs
    · exact upper n _ wide b hr hs
  have ku : k ≤ 18 := by
    by_contra! big
    have pow : (10:ℕ)^19 ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
    have h := (Nat.le_div_iff_mul_le (by positivity : 0<10^k)).mp bounds.1
    omega
  have idx : k-10 ∈ ([5,6,7,8] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have head := coversLeading hr hs (k-10) 10 (by
    rw [show 10+(k-10) = k by omega]
    exact prior)
  have tail := covers hr hs 9 (by omega)
  obtain ⟨i,_,sz,bad⟩ := separated _ idx _ head _ tail
  have join : n/10^10*10^10+n%10^10 = n := by simpa only [Nat.mul_comm] using Nat.div_add_mod n (10^10)
  rw [join] at sz bad
  have good := hs.1 _ (at_place sz)
  omega

def H1 : Prop := ∀ n t : ℕ, 10^24 ≤ n →
    n/10^t ∈ ([7467567574,7467567645,7467567646,7467567647,7467567654,7467646646,7467646647,7467646654,7467646655,7467646656,7467646666,7467646667] : List ℕ) →
    P1 n → P1 (n^2) → False

def H2 : Prop := ∀ n t : ℕ, 10^24 ≤ n →
    n/10^t ∈ ([7467767774,7467767775,7467767776,7467767777,7467774464,7467774465,7467774466,7467774477,7467774544,7467774545,7467774546,7467775744,7467775745,7467775755,7467775756,7467775757] : List ℕ) →
    P1 n → P1 (n^2) → False

theorem main : H1 → H2 → OMA.R_oeis_a257534_R2_H1_R1.H2 := by
  exact reduce_window

end OMA.R_oeis_a257534_R2_H1_R1_H2_R2
