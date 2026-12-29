import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Primitive-length restriction and remaining upper middle cone
Discard repeated traversals by factoring the minimal deterministic odd cycle.
The exponent-nine telescoping inequality for sorted odd units bounds the primitive
parameter v by 94 in the range u≤2v. Rotate the primitive cycle to end in
exponent one, preserving exactly the inherited folded equation and all guards.
-/
-- Credit: @TheBeems; public finite descent foundation by @connoranderson and @survexman.
namespace PolyCert

private abbrev P := List Nat

private def ev (x : Nat) : P → Nat
  | [] => 0
  | a :: as => a + x * ev x as

private def add : P → P → P
  | [] , bs => bs
  | as , [] => as
  | a :: as , b :: bs => (a + b) :: add as bs

private def scale (a : Nat) : P → P
  | [] => []
  | b :: bs => (a * b) :: scale a bs

private def mul : P → P → P
  | [] , _ => []
  | a :: as , bs => add (scale a bs) (0 :: mul as bs)

private def pow (p : P) : Nat → P
  | 0 => [1]
  | n + 1 => mul p (pow p n)

theorem ev_add (x : Nat) (p q : P) : ev x (add p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [add , ev]
  | cons a as ih =>
    cases q with
    | nil => simp [add , ev]
    | cons b bs => simp [add , ev , ih , Nat.mul_add , Nat.add_assoc , Nat.add_comm , Nat.add_left_comm]

theorem ev_scale (x a : Nat) (p : P) : ev x (scale a p) = a * ev x p := by
  induction p with
  | nil => simp [scale , ev]
  | cons b bs ih => simp [scale , ev , ih , Nat.mul_add , Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]

theorem ev_mul (x : Nat) (p q : P) : ev x (mul p q) = ev x p * ev x q := by
  induction p with
  | nil => simp [mul , ev]
  | cons a as ih => simp [mul , ev_add , ev_scale , ev , ih , Nat.add_mul , Nat.mul_assoc]

theorem ev_pow (x : Nat) (p : P) (n : Nat) : ev x (pow p n) = (ev x p) ^ n := by
  induction n with
  | zero => simp [pow , ev]
  | succ n ih => simp [pow , ev_mul , ih , Nat.pow_succ , Nat.mul_comm]

private def trim : P → P
  | [] => []
  | a :: as => match trim as with
    | [] => if a = 0 then [] else [a]
    | b :: bs => a :: b :: bs

theorem ev_trim (x : Nat) (p : P) : ev x (trim p) = ev x p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    cases h : trim as with
    | nil =>
      have hh : ev x as = 0 := by simpa [h , ev] using ih.symm
      by_cases ha : a = 0 <;> simp [trim , h , ev , ha , hh]
    | cons b bs => simp [trim , h , ev , ←ih]

private def X : P := [0 , 1]
private def C (a : Nat) : P := [a]
private def X3 : P := mul (C 3) X
private def Y3 : P := mul (C 3) (add X (C 2))
private def P9 : P := pow (mul X3 Y3) 9
private def Q9 : P := pow (mul (add X3 (C 1)) (add Y3 (C 1))) 9
private def PairLeft : P := add (mul (add X (C 4)) P9) (scale 2 Q9)
private def PairRight : P := mul X Q9
private def PairSlack : P := [80707214 , 2450040425 , 33842676042 , 281303347311 , 1567957164984 , 6182169029316 , 17725105693512 , 37407009910284 , 58127024581668 , 66490002772398 , 55996096864716 , 34624198506258 , 15572747598552 , 4993770387060 , 1100044606248 , 155484756252 , 12311362206 , 387420489]

private def SingleP : P := pow X3 9
private def SingleQ : P := pow (add X3 (C 1)) 9
private def SingleLeft : P := add (mul (add X (C 1)) SingleP) (scale 2 SingleQ)
private def SingleRight : P := mul X SingleQ
private def SingleSlack : P := [2 , 53 , 621 , 4212 , 18144 , 51030 , 91854 , 96228 , 39366]

theorem pair_coeffs : trim PairLeft = trim (add PairRight PairSlack) := by decide
theorem single_coeffs : trim SingleLeft = trim (add SingleRight SingleSlack) := by decide

theorem ev_congr_trim {p q : P} (h : trim p = trim q) (x : Nat) : ev x p = ev x q := by
  rw [←ev_trim x p , ←ev_trim x q , h]

theorem pair_nat (x : Nat) (hx : 2 ≤ x) :
    (x - 2) * ((3 * x + 1) * (3 * (x + 2) + 1)) ^ 9 ≤ (x + 4) * (3 * x * (3 * (x + 2))) ^ 9 := by
  have h := ev_congr_trim pair_coeffs x
  simp [PairLeft , PairRight , P9 , Q9 , X3 , Y3 , X , C , ev_add , ev_mul , ev_scale , ev_pow , ev] at h
  have he : x = (x - 2) + 2 := by omega
  have hh : x * ((3 * x + 1) * (3 * (x + 2) + 1)) ^ 9 = (x - 2) * ((3 * x + 1) * (3 * (x + 2) + 1)) ^ 9 + 2 * ((3 * x + 1) * (3 * (x + 2) + 1)) ^ 9 := by
    calc
      _ = ((x - 2) + 2) * ((3 * x + 1) * (3 * (x + 2) + 1)) ^ 9 := congrArg (fun z => z * ((3 * x + 1) * (3 * (x + 2) + 1)) ^ 9) he
      _ = _ := Nat.add_mul ..
  omega

theorem single_nat (x : Nat) (hx : 2 ≤ x) :
    (x - 2) * (3 * x + 1) ^ 9 ≤ (x + 1) * (3 * x) ^ 9 := by
  have h := ev_congr_trim single_coeffs x
  simp [SingleLeft , SingleRight , SingleP , SingleQ , X3 , X , C , ev_add , ev_mul , ev_scale , ev_pow , ev] at h
  have he : x = (x - 2) + 2 := by omega
  have hh : x * (3 * x + 1) ^ 9 = (x - 2) * (3 * x + 1) ^ 9 + 2 * (3 * x + 1) ^ 9 := by
    calc
      _ = ((x - 2) + 2) * (3 * x + 1) ^ 9 := congrArg (fun z => z * (3 * x + 1) ^ 9) he
      _ = _ := Nat.add_mul ..
  omega

end PolyCert

namespace PrimitiveDensity

private def OddUnit (n : Nat) : Prop := n % 2 = 1 ∧ n % 3 ≠ 0

theorem unit_residue {n : Nat} (h : OddUnit n) : n % 6 = 1 ∨ n % 6 = 5 := by
  have h2 : (n % 6) % 2 = n % 2 := Nat.mod_mod_of_dvd _ (by decide)
  have h3 : (n % 6) % 3 = n % 3 := Nat.mod_mod_of_dvd _ (by decide)
  obtain ⟨ha , hb⟩ := h
  omega

theorem odd_gap {x y : Nat} (hx : OddUnit x) (hy : OddUnit y) (hxy : x < y) : x + 2 ≤ y := by
  obtain ⟨hx , _⟩ := hx
  obtain ⟨hy , _⟩ := hy
  omega

theorem triple_gap {x y z : Nat} (hx : OddUnit x) (hy : OddUnit y) (hz : OddUnit z)
    (hxy : x < y) (hyz : y < z) : x + 6 ≤ z := by
  have h1 := unit_residue hx
  have h2 := unit_residue hy
  have h3 := unit_residue hz
  omega

private def Nw (x : Nat) : Nat := (3 * x + 1) ^ 9
private def Dw (x : Nat) : Nat := (3 * x) ^ 9

theorem dp {x : Nat} (hx : 0 < x) : 0 < Dw x := Nat.pow_pos (Nat.mul_pos (by decide) hx)

theorem crossMono {m x : Nat} (h : m ≤ x) : Nw x * Dw m ≤ Nw m * Dw x := by
  have hh : (3 * x + 1) * (3 * m) ≤ (3 * m + 1) * (3 * x) := by
    calc
      _ = (3 * x) * (3 * m) + 3 * m := by rw [Nat.add_mul , Nat.one_mul]
      _ ≤ (3 * x) * (3 * m) + 3 * x := Nat.add_le_add_left (Nat.mul_le_mul_left 3 h) _
      _ = _ := by rw [Nat.add_mul , Nat.one_mul , Nat.mul_comm (3 * m) (3 * x)]
  unfold Nw Dw
  rw [←Nat.mul_pow , ←Nat.mul_pow]
  exact Nat.pow_le_pow_left hh 9

theorem single_bound {m x : Nat} (hm : 2 < m) (hx : m ≤ x) :
    (m - 2) * Nw x ≤ (m + 1) * Dw x := by
  have hmono := crossMono hx
  have hb : (m - 2) * Nw m ≤ (m + 1) * Dw m := PolyCert.single_nat m (by omega)
  apply Nat.le_of_mul_le_mul_right _ (dp (by omega : 0 < m))
  calc
    _ = (m - 2) * (Nw x * Dw m) := by simp [Nat.mul_assoc]
    _ ≤ (m - 2) * (Nw m * Dw x) := Nat.mul_le_mul_left _ hmono
    _ = (m - 2) * Nw m * Dw x := by simp [Nat.mul_assoc]
    _ ≤ (m + 1) * Dw m * Dw x := Nat.mul_le_mul_right _ hb
    _ = _ := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]

theorem pair_bound {m x y : Nat} (hm : 2 < m) (hx : m ≤ x) (hy : m + 2 ≤ y) :
    (m - 2) * (Nw x * Nw y) ≤ (m + 4) * (Dw x * Dw y) := by
  have h1 := crossMono hx
  have h2 := crossMono hy
  have h12 := Nat.mul_le_mul h1 h2
  have hb : (m - 2) * (Nw m * Nw (m + 2)) ≤ (m + 4) * (Dw m * Dw (m + 2)) := by
    unfold Nw Dw
    rw [←Nat.mul_pow , ←Nat.mul_pow]
    exact PolyCert.pair_nat m (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (dp (by omega : 0 < m)) (dp (by omega : 0 < m + 2)))
  calc
    _ = (m - 2) * ((Nw x * Dw m) * (Nw y * Dw (m + 2))) := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
    _ ≤ (m - 2) * ((Nw m * Dw x) * (Nw (m + 2) * Dw y)) := Nat.mul_le_mul_left _ h12
    _ = ((m - 2) * (Nw m * Nw (m + 2))) * (Dw x * Dw y) := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
    _ ≤ ((m + 4) * (Dw m * Dw (m + 2))) * (Dw x * Dw y) := Nat.mul_le_mul_right _ hb
    _ = _ := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]

private def nums : List Nat → Nat
  | [] => 1
  | x :: xs => Nw x * nums xs

private def dens : List Nat → Nat
  | [] => 1
  | x :: xs => Dw x * dens xs

theorem sorted_density (xs : List Nat) (m : Nat) (hm : 2 < m)
    (hs : xs.Pairwise (· < ·)) (hg : ∀ x ∈ xs , m ≤ x ∧ OddUnit x) :
    (m - 2) * nums xs ≤ (m + 3 * xs.length - 2) * dens xs := by
  cases xs with
  | nil => simp [nums , dens]
  | cons x xs =>
    cases xs with
    | nil =>
      have hx : m ≤ x := (hg x (by simp)).1
      have h := single_bound hm hx
      simp only [nums , dens , Nat.mul_one , List.length_cons , List.length_nil]
      have he : m + 3 * (0 + 1) - 2 = m + 1 := by omega
      rw [he]
      exact h
    | cons y ys =>
      have hX := hg x (by simp)
      have hY := hg y (by simp)
      obtain ⟨hxall , hst⟩ := List.pairwise_cons.mp hs
      obtain ⟨hyall , hsys⟩ := List.pairwise_cons.mp hst
      have hxy := hxall y (by simp)
      have hgap := odd_gap hX.2 hY.2 hxy
      have htail : ∀ z ∈ ys , m + 6 ≤ z ∧ OddUnit z := by
        intro z hz
        have hZ := hg z (by simp [hz])
        have hgap' := triple_gap hX.2 hY.2 hZ.2 hxy (hyall z hz)
        exact ⟨by omega , hZ.2⟩
      have hp := pair_bound hm hX.1 (show m + 2 ≤ y by omega)
      have ht := sorted_density ys (m + 6) (by omega) hsys htail
      have he : m + 6 - 2 = m + 4 := by omega
      have he' : m + 6 + 3 * ys.length - 2 = m + 3 * (ys.length + 1 + 1) - 2 := by omega
      rw [he , he'] at ht
      simp only [nums , dens , List.length_cons]
      apply Nat.le_of_mul_le_mul_right _ (show 0 < m + 4 by omega)
      calc
        _ = ((m - 2) * (Nw x * Nw y)) * ((m + 4) * nums ys) := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
        _ ≤ ((m + 4) * (Dw x * Dw y)) * ((m + 4) * nums ys) := Nat.mul_le_mul_right _ hp
        _ ≤ ((m + 4) * (Dw x * Dw y)) * ((m + 3 * (ys.length + 1 + 1) - 2) * dens ys) := Nat.mul_le_mul_left _ ht
        _ = _ := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
termination_by xs.length

end PrimitiveDensity

namespace PrimitivePeriod

private def iter {α : Type} (f : α → α) : Nat → α → α
  | 0 , x => x
  | n + 1 , x => iter f n (f x)

private def clockSum {α : Type} (f : α → α) (w : α → Nat) : Nat → α → Nat
  | 0 , _ => 0
  | n + 1 , x => w x + clockSum f w n (f x)

theorem iter_add {α : Type} (f : α → α) (n m : Nat) (x : α) :
    iter f (n + m) x = iter f m (iter f n x) := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih => rw [Nat.succ_add] ; simp [iter , ih]

theorem clock_add {α : Type} (f : α → α) (w : α → Nat) (n m : Nat) (x : α) :
    clockSum f w (n + m) x = clockSum f w n x + clockSum f w m (iter f n x) := by
  induction n generalizing x with
  | zero => simp [clockSum , iter]
  | succ n ih => rw [Nat.succ_add] ; simp [clockSum , iter , ih , Nat.add_assoc]

theorem repeat_return {α : Type} {f : α → α} {x : α} {p : Nat} (hp : iter f p x = x) (d : Nat) :
    iter f (p * d) x = x := by
  induction d with
  | zero => simp [iter]
  | succ d ih => rw [Nat.mul_succ , iter_add , ih , hp]

theorem repeat_clock {α : Type} {f : α → α} {x : α} {p : Nat} (hp : iter f p x = x)
    (w : α → Nat) (d : Nat) : clockSum f w (p * d) x = d * clockSum f w p x := by
  induction d with
  | zero => simp [clockSum]
  | succ d ih => rw [Nat.mul_succ , clock_add , repeat_return hp d , ih , Nat.succ_mul]

theorem minimum (P : Nat → Prop) (hex : ∃ n , P n) :
    ∃ p , P p ∧ ∀ j , j < p → ¬ P j := by
  classical
  obtain ⟨n , hn⟩ := hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j , j < n ∧ P j
    · obtain ⟨j , hj , hP⟩ := h
      exact ih j hj hP
    · exact ⟨n , hn , fun j hj hp => h ⟨j , hj , hp⟩⟩

theorem primitive_period {α : Type} (f : α → α) (x : α) (l : Nat) (hl : 0 < l) (hc : iter f l x = x) :
    ∃ p d : Nat , 0 < p ∧ 0 < d ∧ l = p * d ∧ iter f p x = x ∧
      ( ∀ i j : Nat , i < j → j < p → iter f i x ≠ iter f j x) ∧
      ( ∀ w : α → Nat , clockSum f w l x = d * clockSum f w p x) := by
  obtain ⟨p , ⟨hp , hret⟩ , hmin⟩ := minimum (fun n => 0 < n ∧ iter f n x = x) ⟨l , hl , hc⟩
  let d := l / p
  have hdec : l = p * d + l % p := by
    simpa [d , Nat.add_comm] using (Nat.mod_add_div l p).symm
  have hR : iter f (l % p) x = x := by
    have hh : iter f l x = iter f (l % p) x := calc
      _ = iter f (p * d + l % p) x := congrArg (fun n => iter f n x) hdec
      _ = _ := by rw [iter_add , repeat_return hret d]
    exact hh.symm.trans hc
  have hrem : l % p = 0 := by
    by_cases hz : l % p = 0
    · exact hz
    · exact False.elim (hmin (l % p) (Nat.mod_lt l hp) ⟨by omega , hR⟩)
  have hlp : l = p * d := by omega
  have hd : 0 < d := Nat.pos_of_ne_zero (fun hz => by rw [hz , Nat.mul_zero] at hlp ; omega)
  refine ⟨p , d , hp , hd , hlp , hret , ?_ , ?_⟩
  · intro i j hij hj he
    have hclock : i + (p - j) < p := by omega
    have hclock0 : 0 < i + (p - j) := by omega
    have hh := congrArg (iter f (p - j)) he
    rw [←iter_add , ←iter_add , show j + (p - j) = p by omega , hret] at hh
    exact hmin _ hclock ⟨hclock0 , hh⟩
  · intro w
    rw [hlp]
    exact repeat_clock hret w d

theorem lattice_primitive {s l sp lp d u v : Nat} (hd : 0 < d)
    (hs : s = d * sp) (hl : l = d * lp)
    (hS : s = 1054 * u + 3647 * v) (hL : l = 665 * u + 2301 * v)
    (hu : 0 < u) (hv : 0 < v) :
    ∃ up vp : Nat , 0 < up ∧ 0 < vp ∧ u = d * up ∧ v = d * vp ∧
      sp = 1054 * up + 3647 * vp ∧ lp = 665 * up + 2301 * vp := by
  have huEq : 3647 * l = 2301 * s + u := by omega
  have hvEq : 665 * s = 1054 * l + v := by omega
  have hdl : d ∣ l := ⟨lp , hl⟩
  have hds : d ∣ s := ⟨sp , hs⟩
  have hdu : d ∣ u := by
    have hh : d ∣ 3647 * l - 2301 * s := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hdl _) (Nat.dvd_mul_left_of_dvd hds _)
    rw [huEq , Nat.add_sub_cancel_left] at hh
    exact hh
  have hdv : d ∣ v := by
    have hh : d ∣ 665 * s - 1054 * l := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hds _) (Nat.dvd_mul_left_of_dvd hdl _)
    rw [hvEq , Nat.add_sub_cancel_left] at hh
    exact hh
  obtain ⟨up , hup⟩ := hdu
  obtain ⟨vp , hvp⟩ := hdv
  have hup0 : 0 < up := by
    by_cases h : up = 0
    · rw [h , Nat.mul_zero] at hup ; omega
    · omega
  have hvp0 : 0 < vp := by
    by_cases h : vp = 0
    · rw [h , Nat.mul_zero] at hvp ; omega
    · omega
  refine ⟨up , vp , hup0 , hvp0 , hup , hvp , ?_ , ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left hd
    rw [←hs , hS , hup , hvp]
    simp [Nat.mul_add , Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
  · apply Nat.eq_of_mul_eq_mul_left hd
    rw [←hl , hL , hup , hvp]
    simp [Nat.mul_add , Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]

end PrimitivePeriod

namespace PrimitiveTrace
open PrimitiveDensity PrimitivePeriod

theorem nums_perm {xs ys : List Nat} (h : xs.Perm ys) : nums xs = nums ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [nums , ih]
  | swap x y xs => simp [nums , Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem dens_perm {xs ys : List Nat} (h : xs.Perm ys) : dens xs = dens ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [dens , ih]
  | swap x y xs => simp [dens , Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem unsorted_density (xs : List Nat) (m : Nat) (hm : 2 < m) (hn : xs.Nodup)
    (hg : ∀ x ∈ xs , m ≤ x ∧ OddUnit x) :
    (m - 2) * nums xs ≤ (m + 3 * xs.length - 2) * dens xs := by
  let ys := xs.mergeSort (fun a b => decide (a ≤ b))
  have hperm : ys.Perm xs := List.mergeSort_perm _ _
  have hs0 := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (fun a b c hab hbc => by simp at hab hbc ⊢ ; omega)
    (fun a b => by simp ; omega) xs
  have hs : ys.Pairwise (· ≤ ·) := hs0.imp (fun h => of_decide_eq_true h)
  have hn' : ys.Nodup := hperm.symm.nodup hn
  have hs' : ys.Pairwise (· < ·) := List.Pairwise.imp₂ (fun a b hab hne => by omega) hs hn'
  have hg' : ∀ y ∈ ys , m ≤ y ∧ OddUnit y := fun y hy => hg y (hperm.mem_iff.mp hy)
  have h := sorted_density ys m hm hs' hg'
  rw [nums_perm hperm , dens_perm hperm , hperm.length_eq] at h
  exact h

private def trace {α : Type} (f : α → α) : Nat → α → List α
  | 0 , _ => []
  | n + 1 , x => x :: trace f n (f x)

theorem trace_len {α : Type} (f : α → α) (n : Nat) (x : α) : (trace f n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [trace , ih]

theorem trace_mem {α : Type} (f : α → α) (n : Nat) (x y : α) :
    y ∈ trace f n x ↔ ∃ i , i < n ∧ y = iter f i x := by
  induction n generalizing x with
  | zero => simp [trace]
  | succ n ih =>
    simp only [trace , List.mem_cons , ih]
    constructor
    · intro h
      rcases h with rfl | ⟨i , hi , he⟩
      · exact ⟨0 , by omega , rfl⟩
      · exact ⟨i + 1 , by omega , he⟩
    · intro ⟨i , hi , he⟩
      cases i with
      | zero => exact Or.inl he
      | succ i => exact Or.inr ⟨i , by omega , he⟩

theorem trace_nodup {α : Type} (f : α → α) (n : Nat) (x : α)
    (h : ∀ i j : Nat , i < j → j < n → iter f i x ≠ iter f j x) : (trace f n x).Nodup := by
  induction n generalizing x with
  | zero => simp [trace]
  | succ n ih =>
    simp only [trace , List.nodup_cons]
    refine ⟨?_ , ih (f x) (fun i j hij hj => h (i + 1) (j + 1) (by omega) (by omega))⟩
    intro hm
    obtain ⟨i , hi , he⟩ := (trace_mem f n (f x) x).mp hm
    exact h 0 (i + 1) (by omega) (by omega) he

private def stateProd : List Nat → Nat
  | [] => 1
  | x :: xs => x ^ 9 * stateProd xs

theorem stateProd_pos (xs : List Nat) (h : ∀ x ∈ xs , 0 < x) : 0 < stateProd xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    exact Nat.mul_pos (Nat.pow_pos (h x (by simp))) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem dens_product (xs : List Nat) : dens xs = 3 ^ (9 * xs.length) * stateProd xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dens , Dw , stateProd , List.length_cons , ih , Nat.mul_pow , Nat.mul_add , Nat.mul_one , Nat.pow_add]
    simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]

theorem nums_product (f e : Nat → Nat) (n x : Nat)
    (hedge : ∀ i , i < n → 2 ^ (e (iter f i x)) * iter f (i + 1) x = 3 * iter f i x + 1) :
    nums (trace f n x) * x ^ 9 =
      2 ^ (9 * clockSum f e n x) * stateProd (trace f n x) * (iter f n x) ^ 9 := by
  induction n generalizing x with
  | zero => simp [nums , trace , stateProd , clockSum , iter]
  | succ n ih =>
    have h0 : 2 ^ (e x) * f x = 3 * x + 1 := hedge 0 (by omega)
    have h0' : (3 * x + 1) ^ 9 = 2 ^ (9 * e x) * (f x) ^ 9 := by
      rw [←h0 , Nat.mul_pow , ←Nat.pow_mul , Nat.mul_comm (e x) 9]
    have ht := ih (f x) (fun i hi => hedge (i + 1) (by omega))
    simp only [trace , nums , Nw , stateProd , clockSum , iter , Nat.mul_add , Nat.pow_add]
    rw [h0']
    calc
      _ = 2 ^ (9 * e x) * (nums (trace f n (f x)) * (f x) ^ 9) * x ^ 9 := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
      _ = _ := by rw [ht] ; simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]

theorem primitive_product_bound (f e : Nat → Nat) (x m n : Nat) (hm : 2 < m) (hn : 0 < n)
    (hclosed : iter f n x = x)
    (hdist : ∀ i j : Nat , i < j → j < n → iter f i x ≠ iter f j x)
    (hstate : ∀ i , i < n → m ≤ iter f i x ∧ OddUnit (iter f i x))
    (hedge : ∀ i , i < n → 2 ^ (e (iter f i x)) * iter f (i + 1) x = 3 * iter f i x + 1) :
    (m - 2) * 2 ^ (9 * clockSum f e n x) ≤ (m + 3 * n - 2) * 3 ^ (9 * n) := by
  let xs := trace f n x
  have hgood : ∀ y ∈ xs , m ≤ y ∧ OddUnit y := by
    intro y hy
    obtain ⟨i , hi , he⟩ := (trace_mem f n x y).mp hy
    rw [he] ; exact hstate i hi
  have hnd := trace_nodup f n x hdist
  have hb := unsorted_density xs m hm hnd hgood
  have hlen : xs.length = n := trace_len f n x
  have hp : 0 < stateProd xs := stateProd_pos xs (fun y hy => by have := (hgood y hy).1 ; omega)
  have hx0 : 0 < x := by have := (hstate 0 hn).1 ; change m ≤ x at this ; omega
  have hnum := nums_product f e n x hedge
  rw [hclosed] at hnum
  have hnum' : nums xs = 2 ^ (9 * clockSum f e n x) * stateProd xs :=
    Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hx0) hnum
  have hden := dens_product xs
  rw [hnum' , hden , hlen] at hb
  apply Nat.le_of_mul_le_mul_right _ hp
  simpa [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm] using hb

end PrimitiveTrace

namespace PrimitiveGrowth
private def A : Nat := 2 ^ (9 * 1054)
private def B : Nat := 3 ^ (9 * 665)
private def C : Nat := 2 ^ (9 * 3647)
private def D : Nat := 3 ^ (9 * 2301)
private def P : Nat := 100726
private def Q : Nat := 100000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem first : A ≤ B := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem margin : P * B ^ 2 * D ≤ Q * A ^ 2 * C := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ratio_lower (u v : Nat) (h : u ≤ 2 * v) :
    P ^ v * B ^ u * D ^ v ≤ Q ^ v * A ^ u * C ^ v := by
  let d := 2 * v - u
  have hd : u + d = 2 * v := by dsimp [d] ; omega
  have h1 := Nat.pow_le_pow_left first d
  have h2 := Nat.pow_le_pow_left margin v
  have hAd : 0 < A ^ d := Nat.pow_pos (show 0 < A from Nat.pow_pos (by decide : 0 < 2))
  apply Nat.le_of_mul_le_mul_right _ hAd
  calc
    _ ≤ P ^ v * B ^ u * D ^ v * B ^ d := Nat.mul_le_mul_left _ h1
    _ = P ^ v * (B ^ 2) ^ v * D ^ v := by
      rw [←Nat.pow_mul , ←hd , Nat.pow_add] ; simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
    _ ≤ Q ^ v * (A ^ 2) ^ v * C ^ v := by simpa [Nat.mul_pow] using h2
    _ = _ := by rw [←Nat.pow_mul , ←hd , Nat.pow_add] ; simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem large_base : (1048574 : Nat) * P ^ 95 > (1048574 + 10893 * 95) * Q ^ 95 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem large_aux (k : Nat) : (1048574 : Nat) * P ^ (95 + k) > (1048574 + 10893 * (95 + k)) * Q ^ (95 + k) := by
  induction k with
  | zero => exact large_base
  | succ k ih =>
    have hm : (1048574 + 10893 * (95 + k + 1)) * Q ≤ (1048574 + 10893 * (95 + k)) * P := by unfold Q P ; omega
    rw [show 95 + (k + 1) = 95 + k + 1 by omega , Nat.pow_succ , Nat.pow_succ]
    calc
      (1048574 + 10893 * (95 + k + 1)) * (Q ^ (95 + k) * Q)
        = ((1048574 + 10893 * (95 + k + 1)) * Q) * Q ^ (95 + k) := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
      _ ≤ ((1048574 + 10893 * (95 + k)) * P) * Q ^ (95 + k) := Nat.mul_le_mul_right _ hm
      _ = (1048574 + 10893 * (95 + k)) * Q ^ (95 + k) * P := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
      _ < 1048574 * P ^ (95 + k) * P := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = _ := by simp [Nat.mul_assoc]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem large (v : Nat) (hv : 95 ≤ v) : (1048574 : Nat) * P ^ v > (1048574 + 10893 * v) * Q ^ v := by
  obtain ⟨k , hk⟩ := Nat.exists_eq_add_of_le hv
  rw [hk]
  exact large_aux k

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem primitive_v_bound (s l u v : Nat) (hs : s = 1054 * u + 3647 * v) (hl : l = 665 * u + 2301 * v)
    (hc : u ≤ 2 * v) (hb : 1048574 * 2 ^ (9 * s) ≤ (1048574 + 3 * l) * 3 ^ (9 * l)) : v ≤ 94 := by
  have hsPow : 2 ^ (9 * s) = A ^ u * C ^ v := by
    rw [hs , Nat.mul_add , Nat.pow_add]
    unfold A C
    rw [←Nat.pow_mul , ←Nat.pow_mul]
    simp only [Nat.mul_assoc]
  have hlPow : 3 ^ (9 * l) = B ^ u * D ^ v := by
    rw [hl , Nat.mul_add , Nat.pow_add]
    unfold B D
    rw [←Nat.pow_mul , ←Nat.pow_mul]
    simp only [Nat.mul_assoc]
  have hh : 1048574 * A ^ u * C ^ v ≤ (1048574 + 3 * l) * B ^ u * D ^ v := by
    rw [hsPow , hlPow] at hb
    simpa only [Nat.mul_assoc] using hb
  have hr := ratio_lower u v hc
  have hB : 0 < B ^ u * D ^ v := Nat.mul_pos (Nat.pow_pos (show 0 < B from Nat.pow_pos (by decide : 0 < 3))) (Nat.pow_pos (show 0 < D from Nat.pow_pos (by decide : 0 < 3)))
  have hprod : 1048574 * P ^ v ≤ (1048574 + 10893 * v) * Q ^ v := by
    apply Nat.le_of_mul_le_mul_right _ hB
    calc
      _ = 1048574 * (P ^ v * B ^ u * D ^ v) := by simp [Nat.mul_assoc]
      _ ≤ 1048574 * (Q ^ v * A ^ u * C ^ v) := Nat.mul_le_mul_left _ hr
      _ = (1048574 * A ^ u * C ^ v) * Q ^ v := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
      _ ≤ ((1048574 + 3 * l) * B ^ u * D ^ v) * Q ^ v := Nat.mul_le_mul_right _ hh
      _ ≤ ((1048574 + 10893 * v) * B ^ u * D ^ v) * Q ^ v := by
        have hh : 1048574 + 3 * l ≤ 1048574 + 10893 * v := by omega
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))
      _ = _ := by simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
  by_cases h : v ≤ 94
  · exact h
  · exact False.elim (Nat.not_lt_of_ge hprod (large v (by omega)))

end PrimitiveGrowth

namespace PrimitiveOddEdge

private def edge (x : Nat) (p : Nat × Nat) : Prop := 0 < p.1 ∧ p.2 % 2 = 1 ∧ 2 ^ p.1 * p.2 = 3 * x + 1

theorem uniqueness_le {a b y z : Nat} (h : a ≤ b) (hy : y % 2 = 1) (hz : z % 2 = 1)
    (he : 2 ^ a * y = 2 ^ b * z) : a = b ∧ y = z := by
  obtain ⟨q , hq⟩ := Nat.exists_eq_add_of_le h
  have h0 : 2 ^ a * y = 2 ^ a * (2 ^ q * z) := by rw [hq , Nat.pow_add , Nat.mul_assoc] at he ; exact he
  have hyz : y = 2 ^ q * z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h0
  have hq0 : q = 0 := by
    cases q with
    | zero => rfl
    | succ q =>
      rw [Nat.pow_succ , Nat.mul_assoc] at hyz
      have hyz' : y = 2 * (2 ^ q * z) := by simpa [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm] using hyz
      omega
  rw [hq0 , Nat.add_zero] at hq
  rw [hq0 , Nat.pow_zero , Nat.one_mul] at hyz
  exact ⟨hq.symm , hyz⟩

theorem unique_odd_edge {x : Nat} {p q : Nat × Nat} (hp : edge x p) (hq : edge x q) : p = q := by
  obtain ⟨a , y⟩ := p
  obtain ⟨b , z⟩ := q
  obtain ⟨_ , hy , ha⟩ := hp
  obtain ⟨_ , hz , hb⟩ := hq
  have he : 2 ^ a * y = 2 ^ b * z := ha.trans hb.symm
  by_cases h : a ≤ b
  · obtain ⟨rfl , rfl⟩ := uniqueness_le h hy hz he
    rfl
  · obtain ⟨rfl , rfl⟩ := uniqueness_le (by omega : b ≤ a) hz hy he.symm
    rfl

private noncomputable def chosen (x : Nat) : Nat × Nat := by
  classical
  exact if h : ∃ p , edge x p then Classical.choose h else (0 , 0)

theorem chosen_eq {x : Nat} {p : Nat × Nat} (hp : edge x p) : chosen x = p := by
  have hex : ∃ p , edge x p := ⟨p , hp⟩
  unfold chosen
  rw [dif_pos hex]
  exact unique_odd_edge (Classical.choose_spec hex) hp

end PrimitiveOddEdge

open PrimitivePeriod PrimitiveDensity PrimitiveTrace PrimitiveGrowth
namespace PrimitiveCone

theorem primitive_cone_bound (f e : Nat → Nat) (x l u v : Nat)
    (hL : l = 665 * u + 2301 * v) (hS : clockSum f e l x = 1054 * u + 3647 * v)
    (hu : 0 < u) (hv : 0 < v) (hcap : u ≤ 2 * v)
    (hc : iter f l x = x)
    (hstate : ∀ i , i < l → 1048576 ≤ iter f i x ∧ OddUnit (iter f i x))
    (hedge : ∀ i , i < l → 2 ^ (e (iter f i x)) * iter f (i + 1) x = 3 * iter f i x + 1) :
    ∃ p d up vp : Nat , 0 < p ∧ 0 < d ∧ 0 < up ∧ 0 < vp ∧ vp ≤ 94 ∧
      l = p * d ∧ u = d * up ∧ v = d * vp ∧ p = 665 * up + 2301 * vp ∧
      clockSum f e p x = 1054 * up + 3647 * vp ∧ iter f p x = x ∧
      ( ∀ i j : Nat , i < j → j < p → iter f i x ≠ iter f j x) := by
  obtain ⟨p , d , hp , hd , hlp , hpc , hdist , hclock⟩ := primitive_period f x l (by omega) hc
  have hpl : p ≤ l := by
    rw [hlp]
    have hh := Nat.mul_le_mul_left p (show 1 ≤ d by omega)
    simpa using hh
  obtain ⟨up , vp , hup , hvp , heu , hev , hsp , hl'⟩ := lattice_primitive hd (hclock e)
    (show l = d * p by rw [hlp , Nat.mul_comm]) hS hL hu hv
  have hcap' : up ≤ 2 * vp := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [heu , hev] at hcap
    simpa [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm] using hcap
  have hprod := primitive_product_bound f e x 1048576 p (by decide) hp hpc hdist
    (fun i hi => hstate i (by omega)) (fun i hi => hedge i (by omega))
  have hprod' : 1048574 * 2 ^ (9 * clockSum f e p x) ≤ (1048574 + 3 * p) * 3 ^ (9 * p) := by
    rw [show 1048574 + 3 * p = 1048576 + 3 * p - 2 by omega]
    exact hprod
  have hvb := primitive_v_bound (clockSum f e p x) p up vp hsp hl' hcap' hprod'
  exact ⟨p , d , up , vp , hp , hd , hup , hvp , hvb , hlp , heu , hev , hl' , hsp , hpc , hdist⟩
end PrimitiveCone

namespace FoldCore

private def offset : List Nat → Nat
  | [] => 0
  | a :: as => 3 ^ as.length + 2 ^ a * offset as

theorem offset_fold (es : List Nat) :
    (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) es)
    = (es.length , (offset es : Int)) := by
  induction es with
  | nil => rfl
  | cons a as ih => simp [offset , ih , Int.natCast_add , Int.natCast_mul , Int.natCast_pow]

theorem natural_fold (es : List Nat) (x : Nat)
    (h : (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) es).2 =
      ((2 : Int) ^ es.sum - 3 ^ es.length) * x) :
    2 ^ es.sum * x = 3 ^ es.length * x + offset es := by
  rw [offset_fold] at h
  have hh : (offset es : Int) = ((2 : Int) ^ es.sum - 3 ^ es.length) * x := h
  have he : ((2 : Int) ^ es.sum) * (x : Int) = ((3 : Int) ^ es.length) * (x : Int) + (offset es : Int) := by
    rw [Int.sub_mul] at hh
    omega
  have hcast : ((2 ^ es.sum * x : Nat) : Int) = ((3 ^ es.length * x + offset es : Nat) : Int) := by
    simpa [Int.natCast_add , Int.natCast_mul , Int.natCast_pow] using he
  exact Int.ofNat_inj.mp hcast

private inductive OddPath : List Nat → Nat → Nat → Prop
  | nil (x : Nat) (hx : x % 2 = 1) : OddPath [] x x
  | cons (a : Nat) (es : List Nat) (x y z : Nat) (ha : 0 < a) (hx : x % 2 = 1)
      (edge : 2 ^ a * y = 3 * x + 1) (tail : OddPath es y z) : OddPath (a :: es) x z

theorem start_odd {es : List Nat} {x z : Nat} (h : OddPath es x z) : x % 2 = 1 := by
  cases h <;> assumption

theorem end_odd {es : List Nat} {x z : Nat} (h : OddPath es x z) : z % 2 = 1 := by
  induction h with
  | nil x hx => exact hx
  | cons a es x y z ha hx edge tail ih => exact ih

theorem from_natural (es : List Nat) (x z : Nat) (ho : z % 2 = 1)
    (hp : ∀ e ∈ es , 0 < e)
    (he : 2 ^ es.sum * z = 3 ^ es.length * x + offset es) : OddPath es x z := by
  induction es generalizing x with
  | nil =>
    simp [offset] at he
    subst x
    exact .nil z ho
  | cons a es ih =>
    have ha := hp a (by simp)
    have hh : 2 ^ a * (2 ^ es.sum * z) = 3 ^ es.length * (3 * x + 1) + 2 ^ a * offset es := by
      calc
        _ = 2 ^ (a + es.sum) * z := by rw [Nat.pow_add , Nat.mul_assoc]
        _ = 3 ^ (es.length + 1) * x + (3 ^ es.length + 2 ^ a * offset es) := he
        _ = _ := by simp [Nat.pow_succ , Nat.add_mul , Nat.mul_add , Nat.add_assoc , Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
    have hdiv : 2 ^ a ∣ 3 ^ es.length * (3 * x + 1) := by
      have hd := Nat.dvd_sub (Nat.dvd_mul_right (2 ^ a) (2 ^ es.sum * z)) (Nat.dvd_mul_right (2 ^ a) (offset es))
      rw [hh , Nat.add_sub_cancel] at hd
      exact hd
    obtain ⟨y , hy⟩ := Nat.Coprime.dvd_of_dvd_mul_left ((show Nat.Coprime 2 3 by decide).pow a es.length) hdiv
    have hyEq : 2 ^ a * y = 3 * x + 1 := hy.symm
    have ht : 2 ^ es.sum * z = 3 ^ es.length * y + offset es := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
      rw [hh , hy , Nat.mul_add]
      simp [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
    have hxo : x % 2 = 1 := by
      obtain ⟨k , rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [Nat.pow_succ] at hyEq
      have h2 : 3 * x + 1 = 2 * (2 ^ k * y) := by simpa [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm] using hyEq.symm
      omega
    exact .cons a es x y z ha hxo hyEq (ih y (fun b hb => hp b (List.mem_cons_of_mem _ hb)) ht)

theorem folded_path (bs : List Nat) (x : Nat) (ho : x % 2 = 1) (hp : ∀ b ∈ bs , 1 ≤ b)
    (h : (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 =
      ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * x) :
    OddPath (bs ++ [1]) x x := by
  apply from_natural _ x x ho
  · intro b hb
    simp at hb
    rcases hb with hb | rfl
    · exact hp b hb
    · decide
  · apply natural_fold (bs ++ [1]) x
    simpa only [List.sum_append , List.sum_cons , List.sum_nil , List.length_append , List.length_cons , List.length_nil , Nat.add_zero , Nat.zero_add] using h

end FoldCore

open PrimitivePeriod PrimitiveDensity
namespace WalkCore

private noncomputable def next (x : Nat) : Nat := (PrimitiveOddEdge.chosen x).2
private noncomputable def exp (x : Nat) : Nat := (PrimitiveOddEdge.chosen x).1

private def fixedStep (n : Nat) : Nat := if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3 * n + 1) / 2

theorem fixed_one (k : Nat) : iter fixedStep k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => change iter fixedStep k (fixedStep 1) = 1 ; exact ih

theorem fixed_double (y : Nat) : fixedStep (2 * y) = y := by
  unfold fixedStep
  have h : (2 * y) % 2 = 0 := by omega
  rw [if_pos h]
  omega

theorem half_iter (k y : Nat) : iter fixedStep k (2 ^ k * y) = y := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have he : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by simp [Nat.pow_succ , Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
    rw [he]
    change iter fixedStep k (fixedStep (2 * (2 ^ k * y))) = y
    rw [fixed_double]
    exact ih

theorem jump {a x y : Nat} (ha : 0 < a) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (he : 2 ^ a * y = 3 * x + 1) : iter fixedStep a x = y := by
  by_cases hx1 : x = 1
  · subst x
    have hA : PrimitiveOddEdge.edge 1 (a , y) := ⟨ha , hy , he⟩
    have hB : PrimitiveOddEdge.edge 1 (2 , 1) := by unfold PrimitiveOddEdge.edge ; decide
    have h := PrimitiveOddEdge.unique_odd_edge hA hB
    have hy1 : y = 1 := congrArg Prod.snd h
    rw [hy1] ; exact fixed_one a
  · obtain ⟨k , rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have hpow : 2 * (2 ^ k * y) = 3 * x + 1 := by simpa [Nat.pow_succ , Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm] using he
    have hstep : fixedStep x = 2 ^ k * y := by
      unfold fixedStep
      have hodd : ¬ x % 2 = 0 := by omega
      rw [if_neg hodd , if_neg hx1 , ←hpow]
      omega
    change iter fixedStep k (fixedStep x) = y
    rw [hstep]
    exact half_iter k y

theorem unit_of_edge {a x y : Nat} (h : 2 ^ a * y = 3 * x + 1) : y % 3 ≠ 0 := by
  intro hy
  have h3 := congrArg (fun z => z % 3) h
  rw [Nat.mul_mod , hy] at h3
  omega

theorem end_unit {es : List Nat} {x z : Nat} (h : FoldCore.OddPath es x z) (hne : es ≠ []) : z % 3 ≠ 0 := by
  induction h with
  | nil x hx => exact False.elim (hne rfl)
  | cons a es x y z ha hx edge tail ih =>
    by_cases he : es = []
    · subst es
      cases tail
      exact unit_of_edge edge
    · exact ih he

theorem edge_data {a x y : Nat} (ha : 0 < a) (hy : y % 2 = 1) (he : 2 ^ a * y = 3 * x + 1) :
    next x = y ∧ exp x = a := by
  have h := PrimitiveOddEdge.chosen_eq (x := x) (p := (a , y)) (show PrimitiveOddEdge.edge x (a , y) from ⟨ha , hy , he⟩)
  exact ⟨congrArg Prod.snd h , congrArg Prod.fst h⟩

theorem path_raw {es : List Nat} {x z : Nat} (h : FoldCore.OddPath es x z) :
    iter fixedStep es.sum x = z := by
  induction h with
  | nil x hx => rfl
  | cons a es x y z ha hx he tail ih =>
    have hj := jump ha hx (FoldCore.start_odd tail) he
    change iter fixedStep (a + es.sum) x = z
    rw [iter_add , hj]
    exact ih

theorem path_clock {es : List Nat} {x z : Nat} (h : FoldCore.OddPath es x z) :
    iter next es.length x = z ∧ clockSum next exp es.length x = es.sum := by
  induction h with
  | nil x hx => exact ⟨rfl , rfl⟩
  | cons a es x y z ha hx he tail ih =>
    have hd := edge_data ha (FoldCore.start_odd tail) he
    constructor
    · change iter next es.length (next x) = z
      rw [hd.1] ; exact ih.1
    · change exp x + clockSum next exp es.length (next x) = a + es.sum
      rw [hd.1 , hd.2 , ih.2]

theorem path_states {es : List Nat} {x z : Nat} (h : FoldCore.OddPath es x z) (hu : x % 3 ≠ 0) :
    ∀ i , i < es.length → OddUnit (iter next i x) ∧
       2 ^ (exp (iter next i x)) * iter next (i + 1) x = 3 * iter next i x + 1 ∧
       ∃ j , iter fixedStep j (iter next i x) = z := by
  induction h with
  | nil x hx =>
    intro i hi
    exact False.elim (by simp at hi)
  | cons a es x y z ha hx he tail ih =>
    have hd := edge_data ha (FoldCore.start_odd tail) he
    intro i hi
    cases i with
    | zero =>
      refine ⟨⟨hx , hu⟩ , ?_ , ?_⟩
      · change 2 ^ (exp x) * next x = 3 * x + 1
        rwa [hd.1 , hd.2]
      · exact ⟨(a :: es).sum , path_raw (.cons a es x y z ha hx he tail)⟩
    | succ i =>
      have hi' : i < es.length := by simp at hi ; omega
      change OddUnit (iter next i (next x)) ∧
        2 ^ (exp (iter next i (next x))) * iter next (i + 1) (next x) = 3 * iter next i (next x) + 1 ∧
        ∃ j , iter fixedStep j (iter next i (next x)) = z
      rw [hd.1]
      exact ih (unit_of_edge he) i hi'

theorem no_one_cycle {s x : Nat} (hs : 0 < s) (hx : 1 < x) (hc : iter fixedStep s x = x) :
    ∀ j , iter fixedStep j x ≠ 1 := by
  intro j hj
  have hr := repeat_return hc (j + 1)
  have hbig : j ≤ s * (j + 1) := by
    have h := Nat.mul_le_mul_right (j + 1) (show 1 ≤ s by omega)
    omega
  have hdec : s * (j + 1) = j + (s * (j + 1) - j) := by omega
  rw [hdec , iter_add , hj , fixed_one] at hr
  omega

theorem no_one_back {y x lag : Nat} (h : iter fixedStep lag y = x)
    (hs : ∀ j , iter fixedStep j x ≠ 1) : ∀ j , iter fixedStep j y ≠ 1 := by
  intro j hj
  apply hs j
  calc
    _ = iter fixedStep j (iter fixedStep lag y) := by rw [h]
    _ = iter fixedStep (lag + j) y := (iter_add _ _ _ _).symm
    _ = iter fixedStep (j + lag) y := by rw [Nat.add_comm lag j]
    _ = iter fixedStep lag (iter fixedStep j y) := iter_add _ _ _ _
    _ = 1 := by rw [hj , fixed_one]

theorem sum_pos {es : List Nat} {x z : Nat} (h : FoldCore.OddPath es x z) (hne : es ≠ []) : 0 < es.sum := by
  cases h with
  | nil x hx => exact False.elim (hne rfl)
  | cons a es x y z ha hx he tail => simp ; omega

theorem closed_trace {es : List Nat} {x m : Nat} (h : FoldCore.OddPath es x x)
    (hne : es ≠ []) (hx : 1 < x)
    (cut : ∀ n , 0 < n → n < m → ∃ j , iter fixedStep j n = 1) :
    iter next es.length x = x ∧ clockSum next exp es.length x = es.sum ∧
    ( ∀ i , i < es.length → m ≤ iter next i x ∧ OddUnit (iter next i x)) ∧
    ( ∀ i , i < es.length → 2 ^ (exp (iter next i x)) * iter next (i + 1) x = 3 * iter next i x + 1) := by
  have hc := path_clock h
  have hsafe := no_one_cycle (sum_pos h hne) hx (path_raw h)
  have hst := path_states h (end_unit h hne)
  refine ⟨hc.1 , hc.2 , ?_ , fun i hi => (hst i hi).2.1⟩
  intro i hi
  obtain ⟨hunit , _ , lag , hreach⟩ := hst i hi
  refine ⟨?_ , hunit⟩
  by_cases hm : m ≤ iter next i x
  · exact hm
  · obtain ⟨j , hj⟩ := cut (iter next i x) (by have := hunit.1 ; omega) (by omega)
    exact False.elim (no_one_back hreach hsafe j hj)

end WalkCore

open PrimitivePeriod PrimitiveDensity WalkCore
namespace FoldedCone

/-- Exact original folded equation transports to a genuine deterministic primitive odd
trace, including finite lattice bound on the subcone u≤2v. The sole supplied
external premise is positive descent to 1 below 2^20 for the literal fixedStep. -/
theorem actual_middle_primitive
    (cut : ∀ n , 0 < n → n < 1048576 → ∃ j , iter fixedStep j n = 1)
    (u v : Nat) (hu : 0 < u) (hv : 0 < v) (huv : v < u) (hlo : 5 * v < 4 * u) (hhi : 2 * u < 41 * v) (hcap : u ≤ 2 * v)
    (bs : List Nat) (hl : bs.length + 1 = 665 * u + 2301 * v) (hs : bs.sum + 1 = 1054 * u + 3647 * v)
    (hp : ∀ b ∈ bs , 1 ≤ b) (x : Nat) (hx : 1048576 ≤ x) (ho : x % 2 = 1)
    (eqn : (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 =
      ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * x) :
    ∃ p d up vp : Nat , 0 < p ∧ 0 < d ∧ 0 < up ∧ 0 < vp ∧ vp ≤ 94 ∧
      up ≤ 188 ∧ p ≤ 341314 ∧ clockSum next exp p x ≤ 540970 ∧
      bs.length + 1 = p * d ∧ u = d * up ∧ v = d * vp ∧
      p = 665 * up + 2301 * vp ∧ clockSum next exp p x = 1054 * up + 3647 * vp ∧
      iter next p x = x ∧ ( ∀ i j : Nat , i < j → j < p → iter next i x ≠ iter next j x) := by
  let es := bs ++ [1]
  have hpPath : FoldCore.OddPath es x x := FoldCore.folded_path bs x ho hp eqn
  have hsN : es ≠ [] := by simp [es]
  have hlength : es.length = bs.length + 1 := by simp [es]
  have hsum : es.sum = bs.sum + 1 := by simp [es]
  obtain ⟨hc , hclock , hstate , hedge⟩ := closed_trace hpPath hsN (by omega : 1 < x) cut
  have heL : es.length = 665 * u + 2301 * v := hlength.trans hl
  have heS : clockSum next exp es.length x = 1054 * u + 3647 * v := hclock.trans (hsum.trans hs)
  obtain ⟨p , d , up , vp , hp , hd , hup , hvp , hvb , hlp , heu , hev , hl' , hsp , hpc , hdist⟩ :=
    PrimitiveCone.primitive_cone_bound next exp x es.length u v heL heS hu hv hcap hc hstate hedge
  have hcap' : up ≤ 2 * vp := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [heu , hev] at hcap
    simpa [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm] using hcap
  refine ⟨p , d , up , vp , hp , hd , hup , hvp , hvb , by omega , by omega , by omega , ?_ , heu , hev , hl' , hsp , hpc , hdist⟩
  exact hlength.symm.trans hlp

end FoldedCone

open FoldCore WalkCore PrimitivePeriod PrimitiveDensity
namespace RotateCore

private noncomputable def word : Nat → Nat → List Nat
  | 0 , _ => []
  | n + 1 , x => exp x :: word n (next x)

theorem word_len (n x : Nat) : (word n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [word , ih]

theorem word_sum (n x : Nat) : (word n x).sum = clockSum next exp n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [word , ih , clockSum]

theorem from_trace (n x : Nat) (hodd : ∀ i , i ≤ n → iter next i x % 2 = 1)
    (hedge : ∀ i , i < n → 2 ^ (exp (iter next i x)) * iter next (i + 1) x = 3 * iter next i x + 1) :
    OddPath (word n x) x (iter next n x) := by
  induction n generalizing x with
  | zero => exact .nil x (hodd 0 (by omega))
  | succ n ih =>
    have hx : x % 2 = 1 := hodd 0 (by omega)
    have hy : next x % 2 = 1 := hodd 1 (by omega)
    have he : 2 ^ (exp x) * next x = 3 * x + 1 := hedge 0 (by omega)
    have hep : 0 < exp x := by
      by_cases h : exp x = 0
      · rw [h , Nat.pow_zero , Nat.one_mul] at he
        omega
      · omega
    exact .cons (exp x) (word n (next x)) x (next x) (iter next n (next x)) hep hx he
      (ih (next x) (fun i hi => hodd (i + 1) (by omega)) (fun i hi => hedge (i + 1) (by omega)))

theorem path_positive {es : List Nat} {x z : Nat} (h : OddPath es x z) : ∀ e ∈ es , 1 ≤ e := by
  induction h with
  | nil x hx => simp
  | cons a es x y z ha hx he tail ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih b hb

theorem one_mem (es : List Nat) (h : ∀ e ∈ es , 1 ≤ e) (hs : es.sum < 2 * es.length) : 1 ∈ es := by
  have aux : ∀ l : List Nat , ( ∀ e ∈ l , 1 ≤ e) → 1 ∉ l → 2 * l.length ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hp hn
      have ha := hp a (by simp)
      have hna : a ≠ 1 := fun he => hn (by simp [he])
      have htail := ih (fun e he => hp e (List.mem_cons_of_mem _ he)) (fun he => hn (List.mem_cons_of_mem _ he))
      simp ; omega
  by_cases hm : 1 ∈ es
  · exact hm
  · have hh := aux es h hm ; omega

theorem path_split {pre post : List Nat} {x z : Nat} (h : OddPath (pre ++ post) x z) :
    ∃ y , OddPath pre x y ∧ OddPath post y z := by
  induction pre generalizing x with
  | nil => exact ⟨x , .nil x (start_odd h) , h⟩
  | cons a pre ih =>
    cases h with
    | cons a' es x y z ha hx he tail =>
      obtain ⟨w , h1 , h2⟩ := ih tail
      exact ⟨w , .cons a pre x y w ha hx he h1 , h2⟩

theorem path_join {pre post : List Nat} {x y z : Nat} (h1 : OddPath pre x y) (h2 : OddPath post y z) :
    OddPath (pre ++ post) x z := by
  induction h1 with
  | nil x hx => exact h2
  | cons a es x y t ha hx he tail ih => exact .cons a (es ++ post) x y z ha hx he (ih h2)

theorem path_offset {es : List Nat} {x z : Nat} (h : OddPath es x z) :
    2 ^ es.sum * z = 3 ^ es.length * x + offset es := by
  induction h with
  | nil x hx => simp [offset]
  | cons a es x y z ha hx he tail ih =>
    change 2 ^ (a + es.sum) * z = 3 ^ (es.length + 1) * x + (3 ^ es.length + 2 ^ a * offset es)
    calc
      _ = 2 ^ a * (2 ^ es.sum * z) := by rw [Nat.pow_add , Nat.mul_assoc]
      _ = 2 ^ a * (3 ^ es.length * y + offset es) := by rw [ih]
      _ = 3 ^ es.length * (2 ^ a * y) + 2 ^ a * offset es := by simp [Nat.mul_add , Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]
      _ = 3 ^ es.length * (3 * x + 1) + 2 ^ a * offset es := by rw [he]
      _ = _ := by simp [Nat.pow_succ , Nat.add_mul , Nat.mul_add , Nat.add_assoc , Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm]

theorem path_folded {es : List Nat} {x : Nat} (h : OddPath es x x) :
    (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) es).2 =
      ((2 : Int) ^ es.sum - 3 ^ es.length) * x := by
  have hnat := path_offset h
  have hint := congrArg (fun n : Nat => (n : Int)) hnat
  simp [Int.natCast_add , Int.natCast_mul , Int.natCast_pow] at hint
  rw [offset_fold , Int.sub_mul]
  omega

-- Actual rotated word, with no loss of the closed trajectory or its two clocks.
theorem rotate_word {es : List Nat} {x m : Nat} (h : OddPath es x x) (hx : 1 < x) (hone : 1 ∈ es)
    (cut : ∀ n , 0 < n → n < m → ∃ j , iter fixedStep j n = 1) :
    ∃ bs : List Nat , ∃ z : Nat , bs.length + 1 = es.length ∧ bs.sum + 1 = es.sum ∧
      ( ∀ b ∈ bs , 1 ≤ b) ∧ m ≤ z ∧ z % 2 = 1 ∧
      (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 =
        ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * z := by
  have hne : es ≠ [] := by intro he ; rw [he] at hone ; simp at hone
  have hs := no_one_cycle (sum_pos h hne) hx (path_raw h)
  obtain ⟨pre , post , he⟩ := List.append_of_mem hone
  subst es
  obtain ⟨y , hpre , htail⟩ := path_split h
  have htp : OddPath ([1] ++ post) y x := htail
  obtain ⟨z , hsingle , hpost⟩ := path_split htp
  have hrot := path_join (path_join hpost hpre) hsingle
  have hzodd := start_odd hrot
  have hfloor : m ≤ z := by
    by_cases hm : m ≤ z
    · exact hm
    · obtain ⟨j , hj⟩ := cut z (by omega) (by omega)
      exact False.elim (no_one_back (path_raw hpost) hs j hj)
  refine ⟨post ++ pre , z , ?_ , ?_ , ?_ , hfloor , hzodd , ?_⟩
  · simp [List.length_append] ; omega
  · simp [List.sum_append] ; omega
  · intro b hb
    exact path_positive hrot b (List.mem_append.mpr (Or.inl hb))
  · have hh := path_folded hrot
    simpa [List.sum_append , List.length_append , Nat.add_assoc] using hh

end RotateCore

open FoldedCone RotateCore WalkCore PrimitivePeriod PrimitiveDensity
namespace CycleReduction

private def Small : Prop :=
  ∀ u v : Nat , 0 < u → 0 < v → v < u → 5 * v < 4 * u → 2 * u < 41 * v → u ≤ 2 * v → v ≤ 94 →
  ∀ bs : List Nat , bs.length + 1 = 665 * u + 2301 * v → bs.sum + 1 = 1054 * u + 3647 * v →
  ( ∀ b ∈ bs , 1 ≤ b) → ∀ x : Nat , 1048576 ≤ x → x % 2 = 1 →
  (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 ≠
    ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * x

private def Wide : Prop :=
  ∀ u v : Nat , 0 < u → 0 < v → v < u → 5 * v < 4 * u → 2 * u < 41 * v → 2 * v < u →
  ∀ bs : List Nat , bs.length + 1 = 665 * u + 2301 * v → bs.sum + 1 = 1054 * u + 3647 * v →
  ( ∀ b ∈ bs , 1 ≤ b) → ∀ x : Nat , 1048576 ≤ x → x % 2 = 1 →
  (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 ≠
    ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * x

private def Middle : Prop :=
  ∀ u v : Nat , 0 < u → 0 < v → v < u → 5 * v < 4 * u → 2 * u < 41 * v →
  ∀ bs : List Nat , bs.length + 1 = 665 * u + 2301 * v → bs.sum + 1 = 1054 * u + 3647 * v →
  ( ∀ b ∈ bs , 1 ≤ b) → ∀ x : Nat , 1048576 ≤ x → x % 2 = 1 →
  (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 ≠
    ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * x

theorem scale_lt {d a b : Nat} (h : d * a < d * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hh := Nat.mul_le_mul_left d (show b ≤ a by omega)
    omega

theorem reduce_middle (cut : ∀ n , 0 < n → n < 1048576 → ∃ j , iter fixedStep j n = 1) :
    Small → Wide → Middle := by
  intro hsmall hwide u v hu hv huv hlo hhi bs hl hs hp x hx ho eqn
  by_cases cap : u ≤ 2 * v
  · obtain ⟨p , d , up , vp , hp' , hd , hup , hvp , hvb , hub , hlenbound , hsumbound , hld , heu , hev , hlp , hsp , hc , hdist⟩ :=
      actual_middle_primitive cut u v hu hv huv hlo hhi cap bs hl hs hp x hx ho eqn
    have hcap' : up ≤ 2 * vp := by
      apply Nat.le_of_mul_le_mul_left _ hd
      rw [heu , hev] at cap
      simpa [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm] using cap
    have huv' : vp < up := by rw [heu , hev] at huv ; exact scale_lt huv
    have hlo' : 5 * vp < 4 * up := by
      apply scale_lt (d := d)
      rw [heu , hev] at hlo
      simpa [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm] using hlo
    have hhi' : 2 * up < 41 * vp := by
      apply scale_lt (d := d)
      rw [heu , hev] at hhi
      simpa [Nat.mul_assoc , Nat.mul_comm , Nat.mul_left_comm] using hhi
    let es := bs ++ [1]
    have hpPath : FoldCore.OddPath es x x := FoldCore.folded_path bs x ho hp eqn
    have hne : es ≠ [] := by simp [es]
    obtain ⟨_ , _ , hstate , hedge⟩ := closed_trace hpPath hne (by omega : 1 < x) cut
    have hplen : p ≤ es.length := by
      have hlen : es.length = p * d := by simpa [es] using hld
      rw [hlen]
      have hh := Nat.mul_le_mul_left p (show 1 ≤ d by omega)
      simpa using hh
    have hodd : ∀ i , i ≤ p → iter next i x % 2 = 1 := by
      intro i hi
      by_cases he : i = p
      · rw [he , hc] ; exact ho
      · exact (hstate i (by omega)).2.1
    have hwp := from_trace p x hodd (fun i hi => hedge i (by omega))
    rw [hc] at hwp
    have hone : 1 ∈ word p x := by
      apply one_mem _ (path_positive hwp)
      rw [word_sum , word_len , hsp , hlp]
      omega
    obtain ⟨bsp , z , hlz , hsz , hpz , hxz , hoz , eqz⟩ := rotate_word hwp (by omega : 1 < x) hone cut
    rw [word_len , hlp] at hlz
    rw [word_sum , hsp] at hsz
    exact hsmall up vp hup hvp huv' hlo' hhi' hcap' hvb bsp hlz hsz hpz z hxz hoz eqz
  · exact hwide u v hu hv huv hlo hhi (by omega) bs hl hs hp x hx ho eqn

end CycleReduction

open PrimitivePeriod WalkCore
namespace CutCore

theorem fixed_pos {n : Nat} (hn : 0 < n) : 0 < fixedStep n := by
  unfold fixedStep
  split <;> rename_i h
  · omega
  · split <;> omega

theorem iter_pos (j n : Nat) (hn : 0 < n) : 0 < iter fixedStep j n := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih => exact ih (fixedStep n) (fixed_pos hn)

theorem extend_cut (lo hi : Nat)
    (low : ∀ n , 0 < n → n < lo → ∃ j , iter fixedStep j n = 1)
    (band : ∀ n , lo ≤ n → n < hi → ∃ j , iter fixedStep j n < n) :
    ∀ n , 0 < n → n < hi → ∃ j , iter fixedStep j n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hhi
    by_cases hlo : n < lo
    · exact low n hn hlo
    obtain ⟨j , hj⟩ := band n (Nat.le_of_not_gt hlo) hhi
    have hjpos := iter_pos j n hn
    obtain ⟨k , hk⟩ := ih _ hj hjpos (Nat.lt_trans hj hhi)
    refine ⟨j + k , ?_⟩
    rwa [iter_add]

end CutCore


/-! Exact finite descent verification by dyadic affine classes. -/
namespace CompactCycleBand

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def fixedStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3 * n + 1) / 2

private def slope (p y : ℕ) : ℕ := if y % 2 = 0 then p else 3 * p

theorem shift (p q y : ℕ) : T (y + p * (2 * q)) = T y + slope p y * q := by
  have he : (y + p * (2 * q)) % 2 = y % 2 := by
    rw [show y + p * (2 * q) = y + 2 * (p * q) by ring]
    omega
  rw [T , he , T , slope]
  split_ifs with h
  · rw [show y + p * (2 * q) = y + 2 * (p * q) by ring]
    omega
  · rw [show 3 * (y + p * (2 * q)) + 1 = (3 * y + 1) + 2 * (3 * p * q) by ring]
    omega

private def drop (b : ℕ) : ℕ → ℕ → Bool
  | 0 , _ => false
  | t + 1 , y => if y < b then true else drop b t (T y)

theorem drop_sound (b t y : ℕ) (h : drop b t y = true) : ∃ j , T^[j] y < b := by
  induction t generalizing y with
  | zero => simp [drop] at h
  | succ t ih =>
    simp only [drop] at h
    split at h
    · exact ⟨0 , by simpa using (show y < b by assumption)⟩
    · obtain ⟨j , hj⟩ := ih (T y) h
      exact ⟨j + 1 , by rwa [Function.iterate_succ_apply]⟩

private def terminal (hi b d p y : ℕ) : Option Bool :=
  if hi ≤ b then some true else
  if y < b ∧ p ≤ d then some true else
  if hi ≤ b + d then some (drop b 256 y) else none

private def check (hi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0 , b , d , p , y => (terminal hi b d p y).getD false
  | f + 1 , b , d , p , y => match terminal hi b d p y with
    | some v => v
    | none => check hi f b (2 * d) (slope p y) (T y) &&
         check hi f (b + d) (2 * d) (slope p (y + p)) (T (y + p))

theorem terminal_sound {hi b d p y : ℕ} (hd : 0 < d)
    (h : terminal hi b d p y = some true) (q : ℕ) (hq : b + d * q < hi) :
    ∃ j , T^[j] (y + p * q) < b + d * q := by
  unfold terminal at h
  split at h
  · omega
  · split at h
    · rename_i ht
      refine ⟨0 , ?_⟩
      simp only [Function.iterate_zero_apply]
      have hpq := Nat.mul_le_mul_right q ht.2
      omega
    · split at h
      · rename_i hbd
        have h0 : q = 0 := by
          by_contra! hn
          have hh := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hn)
          omega
        subst q
        have hh : drop b 256 y = true := Option.some.inj h
        obtain ⟨j , hj⟩ := drop_sound b 256 y hh
        exact ⟨j , by simpa using hj⟩
      · simp at h

theorem check_sound (hi f b d p y : ℕ) (hd : 0 < d)
    (h : check hi f b d p y = true) : ∀ q , b + d * q < hi →
    ∃ j , T^[j] (y + p * q) < b + d * q := by
  induction f generalizing b d p y with
  | zero =>
    intro q hq
    cases ht : terminal hi b d p y with
    | none => simp [check , ht] at h
    | some v =>
      have hv : v = true := by simpa [check , ht] using h
      exact terminal_sound hd (by rwa [hv] at ht) q hq
  | succ f ih =>
    intro q hq
    cases ht : terminal hi b d p y with
    | some v =>
      have hv : v = true := by simpa [check , ht] using h
      exact terminal_sound hd (by rwa [hv] at ht) q hq
    | none =>
      rw [check , ht , Bool.and_eq_true] at h
      by_cases he : q % 2 = 0
      · have heq : q = 2 * (q / 2) := by omega
        have hb : b + (2 * d) * (q / 2) = b + d * q := by
          rw [show (2 * d) * (q / 2) = d * (2 * (q / 2)) by ring , ← heq]
        obtain ⟨j , hj⟩ := ih b (2 * d) (slope p y) (T y) (by omega) h.1 (q / 2) (by rwa [hb])
        refine ⟨j + 1 , ?_⟩
        rw [Function.iterate_succ_apply , heq , shift]
        simpa only [← hb , ← heq] using hj
      · have heq : q = 2 * (q / 2) + 1 := by omega
        have hb : b + d + (2 * d) * (q / 2) = b + d * q := by
          rw [show b + d + (2 * d) * (q / 2) = b + d * (2 * (q / 2) + 1) by ring , ← heq]
        obtain ⟨j , hj⟩ := ih (b + d) (2 * d) (slope p (y + p)) (T (y + p)) (by omega) h.2 (q / 2) (by rwa [hb])
        refine ⟨j + 1 , ?_⟩
        have harg : y + p * q = y + p + p * (2 * (q / 2)) := by
          calc
            y + p * q = y + p * (2 * (q / 2) + 1) := congrArg (fun z => y + p * z) heq
            _ = _ := by ring
        rw [Function.iterate_succ_apply , harg , shift , ← hb]
        exact hj

theorem transfer (n t : ℕ) : fixedStep^[t] n = T^[t] n ∨ ∃ j ≤ t , fixedStep^[j] n = 1 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rcases ih with he | ⟨j , hj , he⟩
    · by_cases h1 : fixedStep^[t] n = 1
      · exact Or.inr ⟨t , by omega , h1⟩
      · left
        rw [Function.iterate_succ_apply' , Function.iterate_succ_apply' , ← he]
        simp [fixedStep , T , h1]
    · exact Or.inr ⟨j , by omega , he⟩

theorem block_descent (lo hi : ℕ) (h : check hi 20 lo 1 1 lo = true) (n : ℕ)
    (hl : lo ≤ n) (hh : n < hi) (hn : 1 < n) : ∃ j , fixedStep^[j] n < n := by
  obtain ⟨t , ht⟩ := check_sound hi 20 lo 1 1 lo (by decide) h (n - lo) (by simp ; omega)
  have hEq : lo + 1 * (n - lo) = n := by simp ; omega
  rw [hEq] at ht
  rcases transfer n t with he | ⟨j , _ , he⟩
  · exact ⟨t , by rwa [he]⟩
  · exact ⟨j , he.trans_lt hn⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c1 : check 262144 20 131072 1 1 131072 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c2 : check 393216 20 262144 1 1 262144 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c3 : check 524288 20 393216 1 1 393216 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c4 : check 655360 20 524288 1 1 524288 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c5 : check 786432 20 655360 1 1 655360 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c6 : check 917504 20 786432 1 1 786432 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem c7 : check 1048576 20 917504 1 1 917504 = true := by decide +kernel

theorem band : ∀ n : ℕ , 131072 ≤ n → n < 1048576 → ∃ j , fixedStep^[j] n < n := by
  intro n hlo hhi
  by_cases h1 : n < 262144
  · exact block_descent _ _ c1 n hlo h1 (by omega)
  by_cases h2 : n < 393216
  · exact block_descent _ _ c2 n (by omega) h2 (by omega)
  by_cases h3 : n < 524288
  · exact block_descent _ _ c3 n (by omega) h3 (by omega)
  by_cases h4 : n < 655360
  · exact block_descent _ _ c4 n (by omega) h4 (by omega)
  by_cases h5 : n < 786432
  · exact block_descent _ _ c5 n (by omega) h5 (by omega)
  by_cases h6 : n < 917504
  · exact block_descent _ _ c6 n (by omega) h6 (by omega)
  exact block_descent _ _ c7 n (by omega) hhi (by omega)

end CompactCycleBand
namespace CycleCutGlue
open PrimitivePeriod WalkCore
theorem iter_eq (f : Nat → Nat) (n x : Nat) : iter f n x = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)
theorem cut : ∀ n , 0 < n → n < 1048576 → ∃ j , iter fixedStep j n = 1 := by
  apply CutCore.extend_cut 131072 1048576
  · intro n hn hhi
    obtain ⟨j , hj⟩ := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.low n hn hhi
    exact ⟨j , by rw [iter_eq] ; exact hj⟩
  · intro n hlo hhi
    obtain ⟨j , hj⟩ := CompactCycleBand.band n hlo hhi
    exact ⟨j , by rw [iter_eq] ; exact hj⟩
end CycleCutGlue

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
def H1 : Prop :=
  ∀ u v : Nat , 0 < u → 0 < v → v < u → 5 * v < 4 * u → 2 * u < 41 * v → u ≤ 2 * v → v ≤ 94 →
  ∀ bs : List Nat , bs.length + 1 = 665 * u + 2301 * v → bs.sum + 1 = 1054 * u + 3647 * v →
  ( ∀ b ∈ bs , 1 ≤ b) → ∀ x : Nat , 1048576 ≤ x → x % 2 = 1 →
  (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 ≠
    ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * x

def H2 : Prop :=
  ∀ u v : Nat , 0 < u → 0 < v → v < u → 5 * v < 4 * u → 2 * u < 41 * v → 2 * v < u →
  ∀ bs : List Nat , bs.length + 1 = 665 * u + 2301 * v → bs.sum + 1 = 1054 * u + 3647 * v →
  ( ∀ b ∈ bs , 1 ≤ b) → ∀ x : Nat , 1048576 ≤ x → x % 2 = 1 →
  (List.foldr (fun b (p : Nat × Int) => (p.1 + 1 , (3 : Int) ^ p.1 + (2 : Int) ^ b * p.2)) (0 , 0) (bs ++ [1])).2 ≠
    ((2 : Int) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * x

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  exact CycleReduction.reduce_middle CycleCutGlue.cut
end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
