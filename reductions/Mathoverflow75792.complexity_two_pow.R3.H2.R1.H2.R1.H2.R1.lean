import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1
import Mathlib

-- Reduction Mathoverflow75792.complexity_two_pow.R3.H2.R1.H2.R1.H2.R1 of step Mathoverflow75792.complexity_two_pow.R3.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1_H2_R1

open Mathoverflow75792
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1 hiding H1 H2
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1 hiding H1 H2

/-
Two inequalities for powers of two modulo one integer z suffice. For each
fixed z the size conditions bound the exponent, and it suffices to check
only strict decreases in the scaled remainder. Write C for complexity.

The first part below excludes all odd exponents from 179 to 205. It assigns
a list of exponents to any expression and tests the same divisor at several
powers of three. The second part treats all larger exponents by minimizing
the larger factor among affordable factorizations. A possible violation
then forces a single small divisor or a large factor with no tied product.
-/

/-- In the small range, a factor costing at least twice its base two
logarithm can be removed. A minimal obstruction contains no such factor. -/
def H1 : Prop :=
  ∀ z n : ℕ, 2 ≤ z → 207 ≤ n → n%2=1 → z^2 < 2^n → 2 ≤ 2^n%z →
    let S := 2^n%z*2^Nat.sqrt n
    S^3 < z → ((∃ t : ℕ, z=3^t) ∨ 256*S^3 < z) →
    (∀ a b v : ℕ, 2^a*3^b=z → 2^n%z ≠ 2^v) →
    (∀ j : ℕ, 207 ≤ j → j < n → j%2=1 → z^2 < 2^j → 2 ≤ 2^j%z →
      S < 2^j%z*2^Nat.sqrt j) →
    (∀ u v : ℕ, 2 ≤ u → u*v=z → complexity u+complexity v ≤ complexity z → 2^complexity u < u^2) →
    z^6 ≤ 2^(3*complexity z)*S

/-- The large range only needs factors for which every proper product split costs more. -/
def H2 : Prop :=
  ∀ z n : ℕ, 2 ≤ z → 207 ≤ n → n%2=1 → (2*z < 2^n ∧ 2^n < z^2) → 2 ≤ 2^n%z →
    let S := 2^n%z*2^Nat.sqrt n
    256*S^6 < z →
    (∀ a b v : ℕ, 2^a*3^b=z → 2^n%z ≠ 2^v) →
    (∀ j : ℕ, 207 ≤ j → j < n → j%2=1 → (2*z < 2^j ∧ 2^j < z^2) → 2 ≤ 2^j%z →
      S < 2^j%z*2^Nat.sqrt j) →
    (∀ u v : ℕ, 2 ≤ u → u ≤ v → u*v=z → complexity z < complexity u+complexity v) →
    z^6 ≤ 2^(3*complexity z)*S^2

/-
For a representation of m, keep a leading product 3^T * Z, where
Z = 2^a * B and T = d + sum L. The power 3^d divides m.
Each retained addition moves the current d to L. The small terms of the
additions cost h in total. Replacing these sums by the larger summands
loses at most a factor (730/729)^h. A factor B has to be paid for too.

For each k, exponents j ≥ k in L bound the remainder after division by 3^k
from above by M * 2^h / ∏(2 * 3^j), where M = m / 3^d.
-/
lemma two_room {x a : ℕ} (h : Reachable x a) : 2*x ≤ 2^a := by
  induction h with
  | one => decide
  | @add x y a b hx hy ihx ihy =>
    obtain ⟨_,_,_,ha⟩ := hx.dec
    obtain ⟨_,_,_,hb⟩ := hy.dec
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ a+b by omega)
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ a+b by omega)
    rw [pow_succ] at h1 h2
    omega
  | @mul x y a b _ _ ihx ihy =>
    rw [pow_add,← mul_assoc]
    exact Nat.mul_le_mul ihx (by omega)

lemma weight_bound (k : ℕ) (L : List ℕ) :
    (L.map (fun d => if k ≤ d then 2*3^d else 1)).prod ≤ 2^L.length*3^L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons,pow_succ',pow_add]
    have hx : (if k ≤ x then 2*3^x else 1) ≤ 2*3^x := by
      split
      · exact le_rfl
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact (Nat.mul_le_mul hx ih).trans_eq (by ring)

lemma residue_mul {x y a b : ℕ} {L M : List ℕ}
    (hx : ∀ k : ℕ, x%3^k*(L.map (fun d => if k ≤ d then 2*3^d else 1)).prod ≤ 2^a*x)
    (hy : ∀ k : ℕ, y%3^k*(M.map (fun d => if k ≤ d then 2*3^d else 1)).prod ≤ 2^b*y) :
    ∀ k : ℕ, (x*y)%3^k*((L++M).map (fun d => if k ≤ d then 2*3^d else 1)).prod ≤
      2^(a+b)*(x*y) := by
  intro k
  rw [List.map_append,List.prod_append,Nat.mul_mod, pow_add]
  apply (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans
  rw [mul_mul_mul_comm, mul_mul_mul_comm (2^a)]
  exact Nat.mul_le_mul (hx k) (hy k)

lemma residue_add {x y a b d : ℕ} {L : List ℕ} (hx : Reachable x a)
    (hd : 3^d ∣ y) (hl : L.length ≤ b) (hb : 3^(d+L.sum) ≤ y)
    (hy : ∀ k : ℕ, y%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^b*y) :
    ∀ k : ℕ, (x+y)%3^k*((d::L).map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤
      2^(a+b)*(x+y) := by
  intro k
  let W := (L.map (fun j => if k ≤ j then 2*3^j else 1)).prod
  have h : 3^d*W ≤ 2^b*y := by
    have h1 := weight_bound k L
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    calc
      _ ≤ 3^d*(2^b*3^L.sum) := Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _ h2))
      _ = 2^b*3^(d+L.sum) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  rw [List.map_cons,List.prod_cons,Nat.add_mod,pow_add]
  by_cases hdk : k ≤ d
  · have hq : 3^k ∣ y := (pow_dvd_pow _ hdk).trans hd
    rw [if_pos hdk,Nat.mod_eq_zero_of_dvd hq,Nat.add_zero,Nat.mod_mod]
    calc
      _ ≤ x*(2*3^d*W) := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
      _ = 2*x*(3^d*W) := by ring
      _ ≤ 2^a*(2^b*y) := Nat.mul_le_mul (two_room hx) h
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  rw [if_neg hdk,one_mul]
  have hw : W ≤ 2^b*y := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^d)).trans h
  calc
    _ ≤ (x+y%3^k)*W := Nat.mul_le_mul_right _
      ((Nat.mod_le _ _).trans (Nat.add_le_add_right (Nat.mod_le _ _) _))
    _ ≤ x*(2^b*y)+2^b*y := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hw) (hy k)
    _ = (x+1)*(2^b*y) := by ring
    _ ≤ 2^a*(2^b*y) := Nat.mul_le_mul_right _ (plus_one hx)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)

lemma paid_mul {x y i j : ℕ} (hx : x=1 ∨ Reachable x i) (hy : y=1 ∨ Reachable y j) :
    x*y=1 ∨ Reachable (x*y) (i+j) := by
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · exact .inl rfl
  · rw [one_mul]
    exact .inr (hy.le (by omega))
  · rw [mul_one]
    exact .inr (hx.le (by omega))
  exact .inr (hx.mul hy)

lemma paid_two (a : ℕ) : (2:ℕ)^a=1 ∨ Reachable (2^a) (2*a) := by
  by_cases h : a=0
  · exact .inl (by simp [h])
  exact .inr (Reachable.pow 2 a (by decide) (by omega))

/-
Write M = V * U with V dividing Z. For every k the smaller exponents
give a second bound, this time on V times the residue of U − 1. The
factor V is shared by all cuts. This matters at exponent 205.
-/
lemma plus_product {P V A B X Y Z W : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (hP : P ≤ Z) (hV : V ≤ W)
    (ha : Z+P*((X-1)%A) ≤ Z*B) {C : ℕ} (hb : W+V*((Y-1)%A) ≤ W*C) :
    Z*W+P*V*((X*Y-1)%A) ≤ Z*W*(B*C) := by
  let a := (X-1)%A
  let b := (Y-1)%A
  have hm : (X*Y-1)%A ≤ a*b+a+b := by
    rw [show X*Y-1=(X-1)*(Y-1)+(X-1)+(Y-1) by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
      obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
      simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
      have hh : (x+1)*(y+1)=x*y+x+y+1 := by ring
      omega]
    have ha' : X-1 ≡ a [MOD A] := by unfold a; exact (Nat.mod_mod _ _).symm
    have hb' : Y-1 ≡ b [MOD A] := by unfold b; exact (Nat.mod_mod _ _).symm
    exact le_trans (le_of_eq (((ha'.mul hb').add ha').add hb' : _%A=(a*b+a+b)%A)) (Nat.mod_le _ _)
  calc
    _ ≤ Z*W+P*V*(a*b+a+b) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _
    _ = Z*W+P*a*(V*b)+(P*a*V+P*(V*b)) := by ring
    _ ≤ Z*W+P*a*(V*b)+(P*a*W+Z*(V*b)) := Nat.add_le_add_left
      (Nat.add_le_add (Nat.mul_le_mul_left _ hV) (Nat.mul_le_mul_right _ hP)) _
    _ = (Z+P*a)*(W+V*b) := by ring
    _ ≤ _ := by rw [mul_mul_mul_comm Z W B C]; exact Nat.mul_le_mul ha hb

lemma plus_sum {x y i V U Z d A H : ℕ} (hx : Reachable x i)
    (hz : 0 < Z) (hv : V ≤ Z) (hu : 0 < U) (he : y=3^d*(V*U))
    (h : Z+V*((U-1)%3^A) ≤ Z*H) :
    Z+((x+y-1)%3^A) ≤ Z*(2^(i-1)*((if A ≤ d then 1 else 1+3^d)*H)) := by
  obtain ⟨_,_,hx',hi⟩ := hx.dec
  have hX : x ≤ 2^(i-1) := by
    have hh := two_room hx
    rw [show i=i-1+1 by omega,pow_succ'] at hh
    omega
  have hl : Z+(x-1) ≤ Z*2^(i-1) := by
    have hh := Nat.le_mul_of_pos_left (x-1) hz
    have h1 := Nat.mul_le_mul_left Z hX
    rw [show Z*x=Z+Z*(x-1) by calc
        Z*x = Z*(1+(x-1)) := congrArg (Z*·) (by omega)
        _ = _ := by ring] at h1
    omega
  have hH : 1 ≤ H := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at h; omega)
  have ht : (x+y-1)%3^A ≤ x-1+y%3^A := by
    rw [show x+y-1=x-1+y by omega,Nat.add_mod]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_right (Nat.mod_le _ _) _)
  by_cases hA : A ≤ d
  · rw [if_pos hA,one_mul,← mul_assoc]
    have hd : 3^A ∣ y := by rw [he]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hA) _
    rw [Nat.mod_eq_zero_of_dvd hd] at ht
    exact le_trans (by omega : Z+(x+y-1)%3^A ≤ Z*2^(i-1)) (Nat.le_mul_of_pos_right _ hH)
  rw [if_neg hA]
  have hy : y%3^A ≤ 3^d*(Z*H) := by
    have hm : U ≡ 1+(U-1)%3^A [MOD 3^A] := by
      have hb : U-1 ≡ (U-1)%3^A [MOD 3^A] := (Nat.mod_mod _ _).symm
      have h1 := hb.add_left 1
      rwa [show 1+(U-1)=U by omega] at h1
    have hh := (hm.mul_left V).mul_left (3^d)
    rw [← he] at hh
    apply (le_trans (le_of_eq (show y%3^A=_ from hh)) (Nat.mod_le _ _)).trans
    apply Nat.mul_le_mul_left
    rw [mul_add,mul_one]
    omega
  have hp := Nat.le_mul_of_pos_right (Z*2^(i-1)) hH
  have hq := Nat.le_mul_of_pos_right (3^d*(Z*H)) (show 0 < (2:ℕ)^(i-1) by positivity)
  calc
    _ ≤ Z*2^(i-1)*H+3^d*(Z*H)*2^(i-1) := by omega
    _ = _ := by ring

-- The two bounds compose using concatenation at a product.
lemma price_multiply {x y i j d h a B e f g b C l : ℕ} {L M : List ℕ}
    (hx : 3^d ∣ x ∧ L.length ≤ h ∧ 0 < B ∧ 3*(d+L.sum)+2*a+e+h ≤ i ∧
    B^256 ≤ 2^(127*e) ∧ (B=1 ∨ Reachable B e) ∧
    3^(d+L.sum)*2^a*B ≤ x ∧
    x*729^h ≤ 3^(d+L.sum)*2^a*B*730^h ∧
    (∀ k : ℕ, x%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*x) ∧
    ∃ V U : ℕ, x=3^d*(V*U) ∧ V ∣ 2^a*B ∧
      (∀ k : ℕ, (V*U)%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*(V*U)) ∧
      (L.length=h → ∀ k : ℕ, (∀ j ∈ L, k ≤ j) → U ≡ 1 [MOD 3^k]) ∧
      0 < U ∧ ∀ k : ℕ, 2^a*B+V*((U-1)%3^k) ≤
        2^a*B*(2^(h-L.length)*(L.map (fun j => if k ≤ j then 1 else 1+3^j)).prod))
    (hy : 3^f ∣ y ∧ M.length ≤ g ∧ 0 < C ∧ 3*(f+M.sum)+2*b+l+g ≤ j ∧
    C^256 ≤ 2^(127*l) ∧ (C=1 ∨ Reachable C l) ∧
    3^(f+M.sum)*2^b*C ≤ y ∧
    y*729^g ≤ 3^(f+M.sum)*2^b*C*730^g ∧
    (∀ k : ℕ, y%3^k*(M.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^g*y) ∧
    ∃ V U : ℕ, y=3^f*(V*U) ∧ V ∣ 2^b*C ∧
      (∀ k : ℕ, (V*U)%3^k*(M.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^g*(V*U)) ∧
      (M.length=g → ∀ k : ℕ, (∀ j ∈ M, k ≤ j) → U ≡ 1 [MOD 3^k]) ∧
      0 < U ∧ ∀ k : ℕ, 2^b*C+V*((U-1)%3^k) ≤
        2^b*C*(2^(g-M.length)*(M.map (fun j => if k ≤ j then 1 else 1+3^j)).prod)) :
    3^(d+f) ∣ (x*y) ∧ (L++M).length ≤ (h+g) ∧ 0 < (B*C) ∧ 3*((d+f)+(L++M).sum)+2*(a+b)+(e+l)+(h+g) ≤ i+j ∧
    (B*C)^256 ≤ 2^(127*(e+l)) ∧ (B*C=1 ∨ Reachable (B*C) (e+l)) ∧
    3^((d+f)+(L++M).sum)*2^(a+b)*(B*C) ≤ (x*y) ∧
    (x*y)*729^(h+g) ≤ 3^((d+f)+(L++M).sum)*2^(a+b)*(B*C)*730^(h+g) ∧
    (∀ k : ℕ, (x*y)%3^k*((L++M).map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^(h+g)*(x*y)) ∧
    ∃ V U : ℕ, (x*y)=3^(d+f)*(V*U) ∧ V ∣ 2^(a+b)*(B*C) ∧
      (∀ k : ℕ, (V*U)%3^k*((L++M).map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^(h+g)*(V*U)) ∧
      ((L++M).length=(h+g) → ∀ k : ℕ, (∀ j ∈ (L++M), k ≤ j) → U ≡ 1 [MOD 3^k]) ∧
      0 < U ∧ ∀ k : ℕ, 2^(a+b)*(B*C)+V*((U-1)%3^k) ≤
        2^(a+b)*(B*C)*(2^((h+g)-(L++M).length)*((L++M).map (fun j => if k ≤ j then 1 else 1+3^j)).prod) := by
  obtain ⟨h1,h2,h3,h4,h5,hB0,h6,h7,h8,V,U,he,hv,hw,hu,up,us⟩ := hx
  obtain ⟨k1,k2,k3,k4,k5,hC0,k6,k7,k8,Z,W,ke,kv,kw,ku,wp,ws⟩ := hy
  refine ⟨?_,?_,Nat.mul_pos h3 k3,?_,?_,paid_mul hB0 hC0,?_,?_,
    residue_mul h8 k8,V*Z,U*W,?_,?_,?_,?_,Nat.mul_pos up wp,?_⟩
  · rw [pow_add]; exact Nat.mul_dvd_mul h1 k1
  · rw [List.length_append]; omega
  · rw [List.sum_append]; omega
  · rw [mul_pow,mul_add,pow_add]
    exact Nat.mul_le_mul h5 k5
  · rw [List.sum_append,show d+f+(L.sum+M.sum)=(d+L.sum)+(f+M.sum) by omega,
      pow_add 3 (d+L.sum), pow_add]
    convert Nat.mul_le_mul h6 k6 using 1
    ring
  · rw [List.sum_append,show d+f+(L.sum+M.sum)=(d+L.sum)+(f+M.sum) by omega,
      pow_add 3 (d+L.sum),pow_add 2,pow_add 729,pow_add 730]
    convert Nat.mul_le_mul h7 k7 using 1 <;> ring
  · rw [he,ke,pow_add]; ring
  · rw [pow_add,mul_mul_mul_comm (2^a)]
    exact Nat.mul_dvd_mul hv kv
  · rw [mul_mul_mul_comm V Z U W]
    exact residue_mul hw kw
  · intro hl r hr
    rw [List.length_append] at hl
    have h1' := hu (by omega) r (fun t ht => hr t (List.mem_append_left _ ht))
    have h2' := ku (by omega) r (fun t ht => hr t (List.mem_append_right _ ht))
    simpa using h1'.mul h2'

  intro k
  rw [List.length_append,List.map_append,List.prod_append,
    show h+g-(L.length+M.length)=(h-L.length)+(g-M.length) by omega,
    pow_add,pow_add,mul_mul_mul_comm (2^a),mul_mul_mul_comm (2^(h-L.length))]
  exact plus_product up wp (Nat.le_of_dvd (by positivity) hv) (Nat.le_of_dvd (by positivity) kv)
    (us k) (ws k)

-- At an addition the leading exponent becomes the first entry of the list.
lemma price_add {x y i j d h a B e : ℕ} {L : List ℕ}
    (hx : Reachable x i) (hxy : 729*x ≤ y)
    (hy : 3^d ∣ y ∧ L.length ≤ h ∧ 0 < B ∧ 3*(d+L.sum)+2*a+e+h ≤ j ∧
    B^256 ≤ 2^(127*e) ∧ (B=1 ∨ Reachable B e) ∧
    3^(d+L.sum)*2^a*B ≤ y ∧
    y*729^h ≤ 3^(d+L.sum)*2^a*B*730^h ∧
    (∀ k : ℕ, y%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*y) ∧
    ∃ V U : ℕ, y=3^d*(V*U) ∧ V ∣ 2^a*B ∧
      (∀ k : ℕ, (V*U)%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*(V*U)) ∧
      (L.length=h → ∀ k : ℕ, (∀ j ∈ L, k ≤ j) → U ≡ 1 [MOD 3^k]) ∧
      0 < U ∧ ∀ k : ℕ, 2^a*B+V*((U-1)%3^k) ≤
        2^a*B*(2^(h-L.length)*(L.map (fun j => if k ≤ j then 1 else 1+3^j)).prod)) :
    3^(0:ℕ) ∣ (x+y) ∧ (d::L).length ≤ (i+h) ∧ 0 < B ∧ 3*((0:ℕ)+(d::L).sum)+2*a+e+(i+h) ≤ i+j ∧
    B^256 ≤ 2^(127*e) ∧ (B=1 ∨ Reachable B e) ∧
    3^((0:ℕ)+(d::L).sum)*2^a*B ≤ (x+y) ∧
    (x+y)*729^(i+h) ≤ 3^((0:ℕ)+(d::L).sum)*2^a*B*730^(i+h) ∧
    (∀ k : ℕ, (x+y)%3^k*((d::L).map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^(i+h)*(x+y)) ∧
    ∃ V U : ℕ, (x+y)=3^(0:ℕ)*(V*U) ∧ V ∣ 2^a*B ∧
      (∀ k : ℕ, (V*U)%3^k*((d::L).map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^(i+h)*(V*U)) ∧
      ((d::L).length=(i+h) → ∀ k : ℕ, (∀ j ∈ (d::L), k ≤ j) → U ≡ 1 [MOD 3^k]) ∧
      0 < U ∧ ∀ k : ℕ, 2^a*B+V*((U-1)%3^k) ≤
        2^a*B*(2^((i+h)-(d::L).length)*((d::L).map (fun j => if k ≤ j then 1 else 1+3^j)).prod) := by
  obtain ⟨h1,h2,h3,h4,h5,hB0,h6,h7,h8,V,U,hy',hv,_,_,hu,hh0⟩ := hy
  obtain ⟨_,_,hx0,hi⟩ := hx.dec
  have hd : 3^(d+L.sum) ≤ y :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^a)).trans
      ((Nat.le_mul_of_pos_right _ h3).trans h6)
  refine ⟨by simp,?_,h3,?_,h5,hB0,?_,?_,residue_add hx h1 h2 hd h8,
    1,x+y,by simp,one_dvd _,?_,?_,by omega,?_⟩
  · rw [List.length_cons]; omega
  · rw [List.sum_cons]; omega
  · rw [List.sum_cons,zero_add]; omega
  · rw [List.sum_cons,zero_add,pow_add 729,pow_add 730]
    have hu : (x+y)*729^i ≤ y*730^i := by
      have he : i=i-1+1 := by omega
      rw [he,pow_succ',pow_succ',← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by decide) _)
    calc
      _ = (x+y)*729^i*729^h := by ring
      _ ≤ y*730^i*729^h := Nat.mul_le_mul_right _ hu
      _ = y*729^h*730^i := by ring
      _ ≤ _ := by convert Nat.mul_le_mul_right (730^i) h7 using 1; ring
  · rw [one_mul]
    exact residue_add hx h1 h2 hd h8
  · intro he k hk
    rw [List.length_cons] at he
    have hx1 : x=1 := by have hh := two_room hx; rw [show i=1 by omega] at hh; omega
    have hk' := hk d (by simp)
    rw [hx1]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.le_add_right 1 y)).mpr
    rw [Nat.add_sub_cancel_left]
    exact (pow_dvd_pow _ hk').trans h1

  intro k
  rw [one_mul,List.length_cons,List.map_cons,List.prod_cons,
    show i+h-(L.length+1)=(i-1)+(h-L.length) by omega,pow_add]
  convert plus_sum hx (by positivity) (Nat.le_of_dvd (by positivity) hv) hu hy' (hh0 k) using 1
  ring

lemma price_leaf {m i d a B e : ℕ} (he : 3^d*2^a*B=m) (hb : 0 < B)
    (hi : 3*d+2*a+e ≤ i) (hB : B^256 ≤ 2^(127*e)) (hb0 : B=1 ∨ Reachable B e) :
    ∃ (L : List ℕ) (d h a B e : ℕ),
    3^d ∣ m ∧ L.length ≤ h ∧ 0 < B ∧ 3*(d+L.sum)+2*a+e+h ≤ i ∧
    B^256 ≤ 2^(127*e) ∧ (B=1 ∨ Reachable B e) ∧
    3^(d+L.sum)*2^a*B ≤ m ∧
    m*729^h ≤ 3^(d+L.sum)*2^a*B*730^h ∧
    (∀ k : ℕ, m%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*m) ∧
    ∃ V U : ℕ, m=3^d*(V*U) ∧ V ∣ 2^a*B ∧
      (∀ k : ℕ, (V*U)%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*(V*U)) ∧
      (L.length=h → ∀ k : ℕ, (∀ j ∈ L, k ≤ j) → U ≡ 1 [MOD 3^k]) ∧
      0 < U ∧ ∀ k : ℕ, 2^a*B+V*((U-1)%3^k) ≤
        2^a*B*(2^(h-L.length)*(L.map (fun j => if k ≤ j then 1 else 1+3^j)).prod) := by
  refine ⟨[],d,0,a,B,e,?_,by simp,hb,by simpa using hi,hB,hb0,by simpa using he.le,
    by simp [he],?_,2^a*B,1,?_,dvd_refl _,?_,?_,by decide,by simp⟩
  · rw [← he,mul_assoc]; exact dvd_mul_right _ _
  · intro k; simpa using Nat.mod_le m (3^k)
  · rw [← he,mul_one,mul_assoc]
  · intro k; simpa using Nat.mod_le (2^a*B) (3^k)
  · intro _ k _; exact Nat.ModEq.refl _

lemma price_sum {x y i j : ℕ} (hx : Reachable x i) (hy : Reachable y j) (h : x ≤ y)
    (ih : ∃ (L : List ℕ) (d h a B e : ℕ),
    3^d ∣ y ∧ L.length ≤ h ∧ 0 < B ∧ 3*(d+L.sum)+2*a+e+h ≤ j ∧
    B^256 ≤ 2^(127*e) ∧ (B=1 ∨ Reachable B e) ∧
    3^(d+L.sum)*2^a*B ≤ y ∧
    y*729^h ≤ 3^(d+L.sum)*2^a*B*730^h ∧
    (∀ k : ℕ, y%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*y) ∧
    ∃ V U : ℕ, y=3^d*(V*U) ∧ V ∣ 2^a*B ∧
      (∀ k : ℕ, (V*U)%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*(V*U)) ∧
      (L.length=h → ∀ k : ℕ, (∀ j ∈ L, k ≤ j) → U ≡ 1 [MOD 3^k]) ∧
      0 < U ∧ ∀ k : ℕ, 2^a*B+V*((U-1)%3^k) ≤
        2^a*B*(2^(h-L.length)*(L.map (fun j => if k ≤ j then 1 else 1+3^j)).prod)) :
    ∃ (L : List ℕ) (d h a B e : ℕ),
    3^d ∣ (x+y) ∧ L.length ≤ h ∧ 0 < B ∧ 3*(d+L.sum)+2*a+e+h ≤ i+j ∧
    B^256 ≤ 2^(127*e) ∧ (B=1 ∨ Reachable B e) ∧
    3^(d+L.sum)*2^a*B ≤ (x+y) ∧
    (x+y)*729^h ≤ 3^(d+L.sum)*2^a*B*730^h ∧
    (∀ k : ℕ, (x+y)%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*(x+y)) ∧
    ∃ V U : ℕ, (x+y)=3^d*(V*U) ∧ V ∣ 2^a*B ∧
      (∀ k : ℕ, (V*U)%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*(V*U)) ∧
      (L.length=h → ∀ k : ℕ, (∀ j ∈ L, k ≤ j) → U ≡ 1 [MOD 3^k]) ∧
      0 < U ∧ ∀ k : ℕ, 2^a*B+V*((U-1)%3^k) ≤
        2^a*B*(2^(h-L.length)*(L.map (fun j => if k ≤ j then 1 else 1+3^j)).prod) := by
  obtain ⟨_,_,hx0,hi⟩ := hx.dec
  obtain ⟨_,_,hy0,hj⟩ := hy.dec
  by_cases hs : (x+y)^256 ≤ 2^(127*(i+j))
  · exact price_leaf (d:=0) (a:=0) (B:=x+y) (by simp) (by omega) (by omega) hs (.inr (hx.add hy))
  by_cases hl : 5 ≤ x+y
  · have hd := near_floor hx hy h hl (lt_of_not_ge hs)
    have h14 := (inner_small hx hy h hd (lt_of_not_ge hs)).2
    obtain ⟨L,d,b,a,B,e,ih⟩ := ih
    exact ⟨_,_,_,_,_,_,price_add hx (offset_small (by omega) hd (by decide) h14) ih⟩
  have hb := cube_bound (hx.add hy)
  rcases (show x+y=2 ∨ x+y=3 ∨ x+y=4 by omega) with he|he|he
  · exact price_leaf (d:=0) (a:=1) (B:=1) (e:=0) (by omega) (by decide) (by omega) (by decide) (.inl rfl)
  · have h3 : 3 ≤ i+j := by
      have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (he ▸ hb : 3^3 ≤ 3^(i+j))
      exact hh
    exact price_leaf (d:=1) (a:=0) (B:=1) (e:=0) (by omega) (by decide) (by omega) (by decide) (.inl rfl)
  have h4 : 4 ≤ i+j := by
    by_contra! hh
    have hv := hb.trans (Nat.pow_le_pow_right (by decide) (show i+j ≤ 3 by omega))
    rw [he] at hv
    omega
  exact price_leaf (d:=0) (a:=2) (B:=1) (e:=0) (by omega) (by decide) (by omega) (by decide) (.inl rfl)

theorem residue_price {m i : ℕ} (h : Reachable m i) :
    ∃ (L : List ℕ) (d h a B e : ℕ),
    3^d ∣ m ∧ L.length ≤ h ∧ 0 < B ∧ 3*(d+L.sum)+2*a+e+h ≤ i ∧
    B^256 ≤ 2^(127*e) ∧ (B=1 ∨ Reachable B e) ∧
    3^(d+L.sum)*2^a*B ≤ m ∧
    m*729^h ≤ 3^(d+L.sum)*2^a*B*730^h ∧
    (∀ k : ℕ, m%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*m) ∧
    ∃ V U : ℕ, m=3^d*(V*U) ∧ V ∣ 2^a*B ∧
      (∀ k : ℕ, (V*U)%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*(V*U)) ∧
      (L.length=h → ∀ k : ℕ, (∀ j ∈ L, k ≤ j) → U ≡ 1 [MOD 3^k]) ∧
      0 < U ∧ ∀ k : ℕ, 2^a*B+V*((U-1)%3^k) ≤
        2^a*B*(2^(h-L.length)*(L.map (fun j => if k ≤ j then 1 else 1+3^j)).prod) := by
  induction h with
  | one => exact price_leaf (d:=0) (a:=0) (B:=1) (e:=0) rfl (by decide) (by decide) (by decide) (.inl rfl)
  | mul _ _ ix iy =>
    obtain ⟨L,d,b,a,B,e,ix⟩ := ix
    obtain ⟨M,f,c,g,C,l,iy⟩ := iy
    exact ⟨_,_,_,_,_,_,price_multiply ix iy⟩
  | @add x y a b hx hy ix iy =>
    rcases le_total x y with h|h
    · exact price_sum hx hy h iy
    rw [add_comm x y,add_comm a b]
    exact price_sum hy hx h ix

-- Five copies of the 256th power reduce the rounding loss.
lemma charge_at {n a c d t e P B j : ℕ} (h2 : (2^n)^1280 ≤ 2^j*P^1280)
    (hp : 2^d*3^t*B=P) (hc : 2*d+3*t+e ≤ c)
    (hb : B^256 ≤ 2^(127*e)) (hs : a+c+Nat.sqrt n < 2*n) :
    640*(a+Nat.sqrt n)+640+5*e ≤ 109*t+j ∧
    10*n+635*(a+Nat.sqrt n)+635 ≤ 10*d+124*t+j := by
  have ht : (3^t)^1280 ≤ (2:ℕ)^(2029*t) := by
    rw [← pow_mul,mul_comm t,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have hb' : B^1280 ≤ 2^(635*e) := by
    have h5 := Nat.pow_le_pow_left hb 5
    rw [← pow_mul,← pow_mul,show 127*e*5=635*e by omega,show (256:ℕ)*5=1280 by decide] at h5
    exact h5
  have hh : P^1280 ≤ 2^(d*1280+2029*t+635*e) := by
    rw [← hp,mul_pow,mul_pow,← pow_mul 2,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hb'
  have hm := h2.trans (Nat.mul_le_mul_left _ hh)
  rw [← pow_mul,← pow_add] at hm
  have hx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hm
  omega

lemma first_loss {n x M : ℕ} (hn : 179 ≤ n) (hx : 0 < x)
    (he : x+1+M=2^n) (hx17 : x^17 < M) : 4096*2^n ≤ 4097*M := by
  by_cases h : x=1
  · have ho := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 ≤ n)
    omega
  have h2 := Nat.mul_le_mul_right x (Nat.pow_le_pow_left (show 2 ≤ x by omega) 16)
  rw [← pow_succ,show (16:ℕ)+1=17 by decide] at h2
  omega

lemma height_price {n M c T a B e h i : ℕ} (h0 : 4096*2^n ≤ 4097*M)
    (h1 : M*729^h ≤ 3^T*2^a*B*730^h) (hb : B^256 ≤ 2^(127*e))
    (hc : 3*T+2*a+e+h ≤ c) (hcut : i+c+Nat.sqrt n < 2*n) :
    640*(i+h+Nat.sqrt n)+640+5*e ≤ 109*T+(3*h+1) ∧
    10*n+635*(i+h+Nat.sqrt n)+635 ≤ 10*a+124*T+(3*h+1) := by
  have hx := power_ratio h0 (by decide) (by decide +kernel : (4097:ℕ)^1280 ≤ 2*4096^1280)
  have hs : (730^h)^1280 ≤ (2:ℕ)^(3*h)*(729^h)^1280 := by
    rw [← pow_mul,mul_comm h,pow_mul,← pow_mul 729,mul_comm h,pow_mul 729,pow_mul 2,← mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  rw [mul_comm M,mul_comm _ (730^h)] at h1
  have hu := power_ratio h1 (by positivity) hs
  have hh := hx.trans (Nat.mul_le_mul_left 2 hu)
  rw [← mul_assoc,← pow_succ'] at hh
  exact charge_at hh (show 2^a*3^T*B=3^T*2^a*B by ring)
    (by omega : 2*a+3*T+e ≤ c-h) hb (by omega)

-- At a borderline exponent the residual product would cost at most 13.
lemma eighty_eight (h : Reachable 88 13) : False := by
  have hd : (11:ℕ) ∣ 88 := by decide
  have hp : Nat.Prime 11 := by decide
  have h23 (a b : ℕ) : ¬(11:ℕ) ∣ 2^a*3^b := by
    intro h0
    rcases hp.dvd_mul.mp h0 with ha|hb
    · exact (by decide : ¬ (11:ℕ) ∣ 2) (hp.dvd_of_dvd_pow ha)
    exact (by decide : ¬ (11:ℕ) ∣ 3) (hp.dvd_of_dvd_pow hb)
  rcases profile h with ⟨a,b,he,_⟩|⟨p,g,a,b,hp',he,_⟩|hh
  · rw [he] at hd
    exact h23 a b hd
  · rw [he] at hd
    have := (hp.dvd_mul.mp hd).resolve_right (h23 a b)
    rcases hp' with ⟨rfl,_⟩|⟨rfl,_⟩ <;> revert this <;> decide
  exact (by decide : ¬11*(88:ℕ)^3 ≤ 4*3^13) hh

lemma rule_124 {x h T a B i e : ℕ}
    (hx : x ≤ 6) (hi : 1 ≤ i) (hj : i+h=6) (ht : T=124)
    (hc : i+h+3*T+2*a+e+14 < 406) (hb : B=1 ∨ Reachable B e)
    (hl : 3^T*2^a*B ≤ 2^203-(x+1))
    (hr : (2^203-(x+1))*729^h ≤ 3^T*2^a*B*730^h) : False := by
  have h5 : h ≤ 5 := by omega
  have hhi : (2^203-(x+1))*729^5 ≤ 3^T*2^a*B*730^5 := by
    rw [show 5=h+(5-h) by omega,pow_add,pow_add,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul hr (Nat.pow_le_pow_left (by decide) _)
  rw [ht,mul_assoc] at hl
  rw [ht,mul_assoc (3^124) (2^a) B] at hhi
  have hn : 2^a*B=88 := by norm_num at hl hhi; omega
  rcases paid_mul (paid_two a) hb with h|h
  · omega
  rw [hn] at h
  exact eighty_eight (h.le (by omega))

lemma small_indices {n x i h T e a : ℕ} (hn : 179 ≤ n) (hu : n ≤ 205)
    (hx : Reachable x i) (hh : 0 < h) (ht : 3^T ≤ 2^n)
    (hp : 640*(i+h+Nat.sqrt n)+640+5*e ≤ 109*T+(3*h+1))
    (hc : i+h+3*T+2*a+e+Nat.sqrt n < 2*n)
    (ha : 10*n+635*(i+h+Nat.sqrt n)+635 ≤ 10*a+124*T+(3*h+1)) :
    i+h ≤ 6 ∧ x ≤ 6 := by
  obtain ⟨_,_,_,hi⟩ := hx.dec
  have hcost : i+h ≤ 6 := by
    by_contra! h
    by_cases h1 : n < 196
    · have hs := Nat.sqrt_le_sqrt hn
      rw [show Nat.sqrt 179=13 by decide +kernel] at hs
      have h2 := (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 124 ≤ T)).trans
        (ht.trans (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 195)))
      exact (by decide +kernel : ¬ (3:ℕ)^124 ≤ 2^195) h2
    have hs := Nat.sqrt_le_sqrt (by omega : 196 ≤ n)
    rw [show Nat.sqrt 196=14 by decide +kernel] at hs
    omega
  refine ⟨hcost,?_⟩
  have hb := (cube_bound hx).trans (Nat.pow_le_pow_right (by decide) (by omega : i ≤ 5))
  by_contra! h
  have := Nat.pow_le_pow_left (by omega : 7 ≤ x) 3
  omega

lemma first_depth {n x d : ℕ} (hn : 179 ≤ n) (hu : n ≤ 205) (ho : n%2=1)
    (hx : x ≤ 6) (hd : 3^d ∣ 2^n-(x+1)) : d ≤ 5 := by
  have tab : ∀ i : Fin 14, 7 < 2^(179+2*i.val)%3^6 := by decide +kernel
  have hh := tab ⟨(n-179)/2,by omega⟩
  dsimp only at hh
  rw [show 179+2*((n-179)/2)=n by omega] at hh
  by_contra! h
  have hm : x+1 ≡ 2^n [MOD 3^6] := (Nat.modEq_iff_dvd' (by
    have := Nat.mod_le (2^n) (3^6); omega)).mpr ((pow_dvd_pow _ h).trans hd)
  exact hh.not_ge (show 2^n%3^6 ≤ 7 from
    (show 2^n%3^6=(x+1)%3^6 from hm.symm).trans_le ((Nat.mod_le _ _).trans (by omega)))

lemma missing_interval {n x h T a B i : ℕ} (hn : n=193 ∨ n=195)
    (hx : x ≤ 6) (hi : 1 ≤ i) (hj : i+h=5) (ht : T=112)
    (ha : 10*n+635*(i+h+Nat.sqrt n)+635 ≤ 10*a+124*T+(3*h+1))
    (hl : 3^T*2^a*B ≤ 2^n-(x+1))
    (hr : (2^n-(x+1))*729^h ≤ 3^T*2^a*B*730^h) : False := by
  have hn' : 193 ≤ n := by omega
  have hs := Nat.sqrt_le_sqrt hn'
  rw [show Nat.sqrt 193=13 by decide +kernel] at hs
  have h4 : h ≤ 4 := by omega
  have ha' : n-183 ≤ a := by omega
  obtain ⟨z,hz⟩ := (show 3^112*2^(n-183) ∣ 3^T*2^a*B from
    dvd_mul_of_dvd_left (Nat.mul_dvd_mul (pow_dvd_pow _ ht.ge) (pow_dvd_pow _ ha')) _)
  have hhi : (2^n-(x+1))*729^4 ≤ 3^T*2^a*B*730^4 := by
    rw [show 4=h+(4-h) by omega,pow_add,pow_add,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul hr (Nat.pow_le_pow_left (by decide) _)
  rw [hz] at hl hhi
  rcases hn with rfl|rfl <;> norm_num at hl hhi <;> omega

lemma two_copies {a B e : ℕ} (hn : 351 ≤ 2^a*B) (hc : 2*a+e ≤ 17)
    (hb : B^256 ≤ 2^(127*e)) : 2 ≤ a := by
  rw [pow_mul] at hb
  by_contra! h
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · have hh := (Nat.pow_le_pow_left (by omega : 351 ≤ B) 256).trans hb
    have he := hh.trans (Nat.pow_le_pow_right (by positivity) (by omega : e ≤ 17))
    exact (by decide +kernel : ¬(351:ℕ)^256 ≤ (2^127)^17) he
  have hh := (Nat.pow_le_pow_left (by omega : 176 ≤ B) 256).trans hb
  have he := hh.trans (Nat.pow_le_pow_right (by positivity) (by omega : e ≤ 15))
  exact (by decide +kernel : ¬(176:ℕ)^256 ≤ (2^127)^15) he

lemma rule_205 {x h T a B i e : ℕ} (hx : x ≤ 6) (hi : 1 ≤ i)
    (hj : i+h=6) (ht : T=124)
    (hc : i+h+3*T+2*a+e+14 < 410) (hb : B=1 ∨ Reachable B e)
    (hb' : B^256 ≤ 2^(127*e))
    (hl : 3^T*2^a*B ≤ 2^205-(x+1))
    (hr : (2^205-(x+1))*729^h ≤ 3^T*2^a*B*730^h) : False := by
  have h5 : h ≤ 5 := by omega
  have hhi : (2^205-(x+1))*729^5 ≤ 3^T*2^a*B*730^5 := by
    rw [show 5=h+(5-h) by omega,pow_add,pow_add,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul hr (Nat.pow_le_pow_left (by decide) _)
  rw [ht,mul_assoc] at hl
  rw [ht,mul_assoc (3^124) (2^a) B] at hhi
  have hn : 351 ≤ 2^a*B ∧ 2^a*B ≤ 353 := by norm_num at hl hhi; omega
  have ha := two_copies hn.1 (by omega : 2*a+e ≤ 17) hb'
  rw [show a=2+(a-2) by omega,pow_add,mul_assoc] at hn
  have h8 : 2^(a-2)*B=88 := by omega
  rcases paid_mul (paid_two (a-2)) hb with h|h
  · omega
  rw [h8] at h
  exact eighty_eight (h.le (by omega))

lemma rule_118 {n x h T a B i : ℕ} (hn : n=205)
    (hx : x ≤ 6) (hi : 1 ≤ i) (hj : i+h=5) (ht : T=118)
    (ha : 10*n+635*(i+h+Nat.sqrt n)+635 ≤ 10*a+124*T+(3*h+1))
    (hl : 3^T*2^a*B ≤ 2^n-(x+1))
    (hr : (2^n-(x+1))*729^h ≤ 3^T*2^a*B*730^h) : False := by
  have hn' : 196 ≤ n := by omega
  have hs := Nat.sqrt_le_sqrt hn'
  rw [show Nat.sqrt 196=14 by decide +kernel] at hs
  have h4 : h ≤ 4 := by omega
  have ha' : n-194 ≤ a := by omega
  obtain ⟨z,hz⟩ := (show 3^118*2^(n-194) ∣ 3^T*2^a*B from
    dvd_mul_of_dvd_left (Nat.mul_dvd_mul (pow_dvd_pow _ ht.ge) (pow_dvd_pow _ ha')) _)
  have hhi : (2^n-(x+1))*729^4 ≤ 3^T*2^a*B*730^4 := by
    rw [show 4=h+(4-h) by omega,pow_add,pow_add,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul hr (Nat.pow_le_pow_left (by decide) _)
  rw [hz] at hl hhi
  subst n; norm_num at hl hhi; omega

/-
Given a lower bound t for the sum of at most l exponents, find k where
the first bound would fail if all l were at least k. Erasing one that
is smaller leaves the lower bound t+1-k for at most l-1 exponents.
-/
lemma all_weights {k : ℕ} {L : List ℕ} (h : ∀ j ∈ L, k ≤ j) :
    (L.map (fun j => if k ≤ j then 2*3^j else 1)).prod = 2^L.length*3^L.sum := by
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [List.map_cons,List.prod_cons,if_pos (h u (by simp)),
      ih (by intro v hv; exact h v (by simp [hv])),
      List.sum_cons,List.length_cons,pow_succ,pow_add]
    ring

lemma drop_weight {M h l t k : ℕ} {L : List ℕ} (hk : 0 < k)
    (hl : L.length ≤ l+1) (ht : t ≤ L.sum)
    (hw : ∀ j : ℕ, M%3^j*(L.map (fun u => if j ≤ u then 2*3^u else 1)).prod ≤ 2^h*M)
    (hs : L.length=l+1 → (∀ u ∈ L, k ≤ u) → False) :
    ∃ F : List ℕ, F.length ≤ l ∧ t+1-k ≤ F.sum ∧
      ∀ j : ℕ, M%3^j*(F.map (fun u => if j ≤ u then 2*3^u else 1)).prod ≤ 2^h*M := by
  by_cases hl' : L.length ≤ l
  · exact ⟨L,hl',by omega,hw⟩
  have hn : ¬∀ u ∈ L, k ≤ u := hs (by omega)
  push Not at hn
  obtain ⟨u,hu,hku⟩ := hn
  have hp := List.perm_cons_erase hu
  have hs' := hp.sum_eq
  rw [List.sum_cons] at hs'
  refine ⟨L.erase u,by rw [List.length_erase_of_mem hu]; omega,by omega,?_⟩
  intro j
  specialize hw j
  rw [(hp.map (fun a => if j ≤ a then 2*3^a else 1)).prod_eq,List.map_cons,List.prod_cons] at hw
  apply le_trans _ hw
  apply Nat.mul_le_mul_left
  apply Nat.le_mul_of_pos_left
  split <;> positivity

lemma exhaust {M h l t : ℕ} {L : List ℕ}
    (hl : L.length ≤ l) (ht : t ≤ L.sum)
    (hw : ∀ j : ℕ, M%3^j*(L.map (fun u => if j ≤ u then 2*3^u else 1)).prod ≤ 2^h*M)
    (test : ℕ → ℕ → Bool) (hb : ∀ t, test 0 t=true → 0<t)
    (hs : ∀ l t, test (l+1) t=true →
      ∃ k : ℕ, 0 < k ∧ 2^h*M < M%3^k*(2^(l+1)*3^t) ∧ test l (t+1-k)=true) :
    test l t=true → False := by
  induction l generalizing L t with
  | zero =>
    intro hc
    have hh := hb t hc
    rw [List.eq_nil_of_length_eq_zero (by omega : L.length=0),List.sum_nil] at ht
    omega
  | succ l ih =>
    intro hc
    obtain ⟨k,hk,hgap,hnext⟩ := hs l t hc
    obtain ⟨F,hF,hT,hW⟩ := drop_weight hk hl ht hw (by
      intro he ha
      have hu := hw k
      rw [all_weights ha,he] at hu
      exact hgap.not_ge ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide : 0 < 3) ht))).trans hu))
    exact ih hF hT hW hnext

-- Conversely, failure after one erasure forces every exponent above the cut.
lemma uncovered {M h t k : ℕ} {L : List ℕ} (hh : 0 < h) (hk : 0 < k)
    (hl : L.length ≤ h) (ht : t ≤ L.sum)
    (hw : ∀ j : ℕ, M%3^j*(L.map (fun u => if j ≤ u then 2*3^u else 1)).prod ≤ 2^h*M)
    (test : ℕ → ℕ → Bool) (hb : ∀ t, test 0 t=true → 0<t)
    (hs : ∀ l t, test (l+1) t=true →
      ∃ k : ℕ, 0 < k ∧ 2^h*M < M%3^k*(2^(l+1)*3^t) ∧ test l (t+1-k)=true)
    (h0 : test (h-1) (t+1-k)=true) :
    L.length=h ∧ ∀ j ∈ L, k ≤ j := by
  by_contra he
  obtain ⟨F,hF,hT,hW⟩ := drop_weight (l:=h-1) hk (by omega : L.length ≤ h-1+1) ht hw
    (fun hlen hall => he ⟨by omega,hall⟩)
  exact exhaust hF hT hW test hb hs h0

lemma unit_product {B : ℕ} {L : List ℕ} (hc : ∀ j ∈ L, B ≤ j) :
    (L.map (fun j => if B ≤ j then 1 else 1+3^j)).prod = 1 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.prod_cons,if_pos (hc a (by simp)),one_mul]
    exact ih (fun j hj => hc j (by simp [hj]))

lemma single_low {M h t b k V U Z : ℕ} {L : List ℕ} (hh : 2 ≤ h)
    (hb' : 0 < b) (hk : 0 < k) (hl : L.length = h) (ht : t ≤ L.sum)
    (hw : ∀ j : ℕ, M%3^j*(L.map (fun u => if j ≤ u then 2*3^u else 1)).prod ≤ 2^h*M)
    (hu : ∀ k : ℕ, (∀ j ∈ L, k ≤ j) → U ≡ 1 [MOD 3^k])
    (hz : Z+V*((U-1)%3^k) ≤ Z*(L.map (fun j => if k ≤ j then 1 else 1+3^j)).prod)
    (hm : 3^t*Z ≤ M)
    (test : ℕ → ℕ → Bool) (hb : ∀ t, test 0 t=true → 0<t)
    (hs : ∀ l t, test (l+1) t=true →
      ∃ k : ℕ, 0 < k ∧ 2^h*M < M%3^k*(2^(l+1)*3^t) ∧ test l (t+1-k)=true)
    (h0 : test (h-2) (t+2-b-k)=true) :
    U%3^b=1%3^b ∨ 3^t*(V*((U-1)%3^k)) ≤ M*3^(b-1) := by
  by_cases hroot : ∀ j ∈ L, b ≤ j
  · exact .inl (hu b hroot)
  right
  push Not at hroot
  obtain ⟨u,hu',hu''⟩ := hroot
  have hp := List.perm_cons_erase hu'
  have hl' : (L.erase u).length ≤ h-2+1 := by rw [List.length_erase_of_mem hu']; omega
  have ht' := hp.sum_eq
  rw [List.sum_cons] at ht'
  have hw' : ∀ j : ℕ, M%3^j*((L.erase u).map (fun a => if j ≤ a then 2*3^a else 1)).prod ≤
      2^h*M := by
    intro j
    specialize hw j
    rw [(hp.map (fun a => if j ≤ a then 2*3^a else 1)).prod_eq,List.map_cons,List.prod_cons] at hw
    apply le_trans _ hw
    apply Nat.mul_le_mul_left
    apply Nat.le_mul_of_pos_left
    split <;> positivity
  have hall : ∀ j ∈ L.erase u, k ≤ j := by
    by_contra hnot
    obtain ⟨F,hF,hT,hW⟩ := drop_weight hk hl' (show t+1-b ≤ (L.erase u).sum by omega) hw'
      (fun _ ha => hnot ha)
    exact exhaust hF (show t+2-b-k ≤ F.sum by omega) hW test hb hs h0
  rw [(hp.map (fun a => if k ≤ a then 1 else 1+3^a)).prod_eq,
    List.map_cons,List.prod_cons,unit_product hall,mul_one] at hz
  have hu0 : (if k ≤ u then 1 else 1+3^u) ≤ 1+3^(b-1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show u ≤ b-1 by omega)
    split
    · exact Nat.le_add_right _ _
    · exact Nat.add_le_add_left this _
  have hz' := hz.trans (Nat.mul_le_mul_left _ hu0)
  rw [mul_add,mul_one] at hz'
  exact (Nat.mul_le_mul_left (3^t) (Nat.le_of_add_le_add_left hz')).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hm)

-- Enumerate only divisors in the allowed congruence class and price interval.
lemma divisor_window (G : ℕ → ℕ → Prop) {V U M Q k h P : ℕ} (he : M=V*U) (hg : G V U)
    (hu : U ≡ 1 [MOD 3^k]) (hv : 0 < V) (hq : 0 < Q)
    (hd : Q*V ∣ P) (hp : 0 < P) (hl : P ≤ M) (hr : M*729^h ≤ P*730^h) :
    ∃ i : Fin (M/(Q*3^k)+1),
      let z := M%3^k+3^k*i.val
      0 < z ∧ M%z=0 ∧ M/z%3^k=1%3^k ∧ G z (M/z) ∧
        M*729^h ≤ Q*z*(M/(Q*z))*730^h := by
  have hm : M%3^k=V%3^k := by
    have hh := hu.mul_left V
    rw [mul_one,← he] at hh
    exact hh
  have h1 := (Nat.le_of_dvd hp hd).trans hl
  have h2 : V/3^k ≤ M/(Q*3^k) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < Q*3^k)).mpr
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left Q (Nat.div_mul_le_self V (3^k))).trans h1
  refine ⟨⟨V/3^k,by omega⟩,?_⟩
  dsimp only
  rw [hm,Nat.mod_add_div]
  refine ⟨hv,Nat.mod_eq_zero_of_dvd ⟨U,he⟩,?_,?_,?_⟩
  · rw [he,Nat.mul_div_cancel_left _ hv]
    exact hu
  · rw [he,Nat.mul_div_cancel_left _ hv]
    exact hg
  apply hr.trans
  apply Nat.mul_le_mul_right
  obtain ⟨D,hD⟩ := hd
  rw [hD] at hl ⊢
  apply Nat.mul_le_mul_left
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < Q*V)).mpr (by rwa [mul_comm])

/-
The local search supplies a checked sequence of cuts. At a saturated
first cut U is 1 modulo 3^k. If needed, the second search leaves at most
one small exponent, so the bound on U − 1 tests the same V once more.
-/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem early_exclusion {n x i h d a B e V U : ℕ} {L : List ℕ}
    (hn : 179 ≤ n) (hu : n ≤ 205) (ho : n%2=1) (hx : Reachable x i) (hh : 0 < h)
    (hl : L.length ≤ h) (hb : 0 < B)
    (he : 2^n-(x+1)=3^d*(V*U))
    (hv : V ∣ 2^a*B)
    (hlo : 3^(d+L.sum)*2^a*B ≤ 2^n-(x+1))
    (hhi : (2^n-(x+1))*729^h ≤ 3^(d+L.sum)*2^a*B*730^h)
    (hpaid : B=1 ∨ Reachable B e)
    (hB' : B^256 ≤ 2^(127*e))
    (hz0 : ∀ k : ℕ, 2^a*B+V*((U-1)%3^k) ≤
        2^a*B*(2^(h-L.length)*(L.map (fun j => if k ≤ j then 1 else 1+3^j)).prod))
    (hc : i+h+3*(d+L.sum)+2*a+e+Nat.sqrt n < 2*n)
    (hprice : 640*(i+h+Nat.sqrt n)+640+5*e ≤ 109*(d+L.sum)+(3*h+1))
    (ha : 10*n+635*(i+h+Nat.sqrt n)+635 ≤ 10*a+124*(d+L.sum)+(3*h+1))
    (hw : ∀ k : ℕ, (V*U)%3^k*(L.map (fun j => if k ≤ j then 2*3^j else 1)).prod ≤ 2^h*(V*U))
    (hs : L.length=h → ∀ k : ℕ, (∀ j ∈ L, k ≤ j) → U ≡ 1 [MOD 3^k]) : False := by
  let seek (M h l t : ℕ) : ℕ :=
    Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ next k => if 2^h*M < M%3^k*(2^l*3^t) then k else next (k+1)) 130 1
  let test (M h : ℕ) : ℕ → ℕ → Bool :=
    Nat.rec (motive:=fun _ => ℕ → Bool)
      (fun t => decide (0 < t))
      (fun (l : ℕ) (next : ℕ → Bool) (t : ℕ) =>
        let k : ℕ := seek M h (l+1) t
        Nat.blt 0 k && Nat.blt (2^h*M) (M%3^k*(2^(l+1)*3^t)) && next (t+1-k))
  let rootCut (n j d : ℕ) :=
    if n=205 then (if j=4 then 15-d else if j=5 then 6-d else 2)
    else if n=203 then (if j=4 then 15 else if j=5 then 5-d else 3)
    else if n=189 ∨ n=191 then (if j=4 then 15 else 6-d)
    else if n=193 then (if j=4 then 12 else if j=5 then 5 else if d=2 then 2 else 3)
    else if n=195 then (if j=4 then 12-d else if j=5 then 3 else d+1)
    else if d=1 then 6 else 7
  let depth (n j : ℕ) :=
    (640*(j+Nat.sqrt n+1)-3*(j-1)-1+108)/109 +
      (if j=5 ∧ (n=193 ∨ n=195) then 1 else if j=6 ∧ n=203 then 1
        else if n=205 ∧ (j=5 ∨ j=6) then 1 else 0)
  let certified (n i h x d : ℕ) : Prop :=
    let j := i+h
    let M := (2^n-(x+1))/3^d
    let t := depth n j-d
    let k := rootCut n j d
    let w := if n=205 ∧ j=5 ∧ 0 < d then 16-d else 0
    let Q := 3^t
    test M h h t=true ∨
      (0 < k ∧ test M h (h-1) (t+1-k)=true ∧
      (w=0 ∨ 2 ≤ h ∧ 0 < w ∧ test M h (h-2) (t+2-6-w)=true) ∧
      M/(Q*3^k) ≤ 2300 ∧ ¬∃ z' : Fin (M/(Q*3^k)+1),
        let z := M%3^k+3^k*z'.val
        0 < z ∧ M%z=0 ∧ M/z%3^k=1%3^k ∧
          (w=0 ∨ M/z%3^6=1%3^6 ∨ Q*(z*((M/z-1)%3^w)) ≤ M*3^5) ∧
          M*729^h ≤ Q*z*(M/(Q*z))*730^h)
  have table : ∀ r : Fin 14, ∀ s : Fin 5, ∀ j : Fin 5,
      let n := 179+2*r.val
      let i := s.val+1
      let h := j.val+1
      i+h ≤ 6 → 3^(depth n (i+h)) ≤ 2^n → ∀ x : Fin 6, (x.val+1)^3 ≤ 3^i →
        ∀ d : Fin 6, 3^d.val ∣ 2^n-(x.val+1+1) → certified n i h (x.val+1) d.val := by
    decide +kernel
  obtain ⟨_,_,hx',hi⟩ := hx.dec
  have h3 : 3^(d+L.sum) ≤ 2^n :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^a)).trans
      ((Nat.le_mul_of_pos_right _ hb).trans (hlo.trans (Nat.sub_le _ _)))
  obtain ⟨hj,h6⟩ := small_indices hn hu hx hh h3 hprice hc ha
  have hdv : 3^d ∣ 2^n-(x+1) := ⟨V*U,he⟩
  have h5 := first_depth hn hu ho h6 hdv
  have hd : depth n (i+h) ≤ d+L.sum := by
    dsimp only [depth]
    split
    · rename_i h0
      obtain ⟨h1,h2⟩ := h0
      have hd' : d+L.sum ≠ 112 := fun h3 =>
        missing_interval h2 h6 (by omega) h1 h3 ha hlo hhi
      have he' : Nat.sqrt n=13 := by rcases h2 with rfl|rfl <;> decide +kernel
      omega
    split
    · rename_i h0
      obtain ⟨h1,rfl⟩ := h0
      have he' : Nat.sqrt 203=14 := by decide +kernel
      have hd' : d+L.sum ≠ 124 := fun h3 =>
        rule_124 h6 (by omega) h1 h3 (by omega) hpaid hlo hhi
      omega
    split
    · rename_i h0
      obtain ⟨rfl,h0⟩ := h0
      have he' : Nat.sqrt 205=14 := by decide +kernel
      rcases h0 with h1|h1
      · have hd' : d+L.sum ≠ 118 := fun h3 =>
          rule_118 rfl h6 (by omega) h1 h3 ha hlo hhi
        omega
      have hd' : d+L.sum ≠ 124 := fun h3 =>
        rule_205 h6 (by omega) h1 h3 (by omega) hpaid hB' hlo hhi
      omega
    omega
  have cert := table ⟨(n-179)/2,by omega⟩ ⟨i-1,by omega⟩ ⟨h-1,by omega⟩
  dsimp only at cert
  rw [show 179+2*((n-179)/2)=n by omega, show i-1+1=i by omega, show h-1+1=h by omega] at cert
  specialize cert hj ((Nat.pow_le_pow_right (by decide) hd).trans h3) ⟨x-1,by omega⟩
  dsimp only at cert
  rw [show x-1+1=x by omega] at cert
  specialize cert (cube_bound hx) ⟨d,by omega⟩ hdv
  let M := V*U
  let k := rootCut n (i+h) d
  let w := if n=205 ∧ i+h=5 ∧ 0 < d then 16-d else 0
  let t := depth n (i+h)-d
  have ht : t ≤ L.sum := by unfold t; omega
  have hz : ∀ u, test M h 0 u = true → 0 < u := by
    intro u hu
    change decide (0 < u)=true at hu
    exact of_decide_eq_true hu
  have htst : ∀ l v, test M h (l+1) v=true →
      ∃ j : ℕ, 0 < j ∧ 2^h*M < M%3^j*(2^(l+1)*3^v) ∧ test M h l (v+1-j)=true := by
    intro l v h0
    let j := seek M h (l+1) v
    change (Nat.blt 0 j && Nat.blt (2^h*M) (M%3^j*(2^(l+1)*3^v)) &&
      test M h l (v+1-j))=true at h0
    rw [Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.blt_eq] at h0
    exact ⟨j,h0.1.1,h0.1.2,h0.2⟩
  have hM : (2^n-(x+1))/3^d=M := by rw [he,Nat.mul_div_cancel_left _ (by positivity)]
  dsimp only [certified] at cert
  rw [hM] at cert
  rcases cert with h0|⟨hk,hts,hsecond,_,hno⟩
  · exact exhaust hl ht hw (test M h) hz htst h0
  have hdiv : 3^t*V ∣ 3^L.sum*(2^a*B) := Nat.mul_dvd_mul (pow_dvd_pow _ ht) hv
  have hbot : 3^L.sum*(2^a*B) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^d)
    rw [he,pow_add] at hlo
    convert hlo using 1
    ring
  have htop : M*729^h ≤ 3^L.sum*(2^a*B)*730^h := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^d)
    rw [he,pow_add] at hhi
    unfold M
    convert hhi using 1 <;> ring
  have hv' := Nat.pos_of_dvd_of_pos hv (by positivity)
  obtain ⟨hlen,hall⟩ := uncovered hh hk hl ht hw (test M h) hz htst hts
  let G := fun v u : ℕ => w=0 ∨ u%3^6=1%3^6 ∨ 3^t*(v*((u-1)%3^w)) ≤ M*3^5
  have hh0 : G V U := by
    rcases hsecond with h0|⟨hh2,hw2,ht2⟩
    · exact .inl h0
    right
    have hzw := hz0 w
    rw [hlen,Nat.sub_self,pow_zero,one_mul] at hzw
    have hzz : 3^t*(2^a*B) ≤ M := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (by decide : 0 < 3) ht)).trans hbot
    exact single_low (b:=6) (k:=w) hh2 (by decide) hw2 hlen ht hw (hs hlen) hzw hzz
      (test M h) hz htst ht2
  exact hno (divisor_window G rfl hh0 (hs hlen k hall) hv' (by positivity) hdiv
    (by positivity) hbot htop)

theorem exponent_bound {n x r y w i j u v : ℕ}
    (hn : 179 ≤ n) (ho : n%2=1) (hx : Reachable x i) (hr : Reachable r j)
    (hy : Reachable y u) (hw : Reachable w v)
    (hs : 730 ≤ r+y) (he : x+1+(r+y)*w=2^n) (hx17 : x^17 < (r+y)*w)
    (hr14 : r^14 < y) (hut : i+j+u+v+Nat.sqrt n < 2*n) : 207 ≤ n := by
  obtain ⟨_,_,hx0,hi⟩ := hx.dec
  obtain ⟨_,_,hr0,hj⟩ := hr.dec
  have hxpos : 0 < x := by omega
  have hrpos : 0 < r := by omega
  obtain ⟨L,f,h,a,B,e,hcy⟩ := residue_price hy
  obtain ⟨G,d,g,b,D,l,hcw⟩ := residue_price hw
  have hz := price_multiply (price_add hr (offset_small hrpos hs (by decide) hr14) hcy) hcw
  have hM : 2^n-(x+1)=(r+y)*w := by omega
  have hnear := first_loss hn hxpos he hx17
  simp only [← hM,zero_add,add_assoc j h g,List.cons_append] at hz
  rw [← hM] at hnear
  obtain ⟨_,hl,hb,hc,heB,hbp,hlo,hhi,_,V,U,hVU,hV,hW,hU,_,hR⟩ := hz
  obtain ⟨hcharge,hprice⟩ := height_price hnear hhi heB hc
    (by omega : i+(j+u+v)+Nat.sqrt n < 2*n)
  by_contra! hu
  exact early_exclusion hn (by omega) ho hx (by omega) hl hb hVU hV hlo hhi
    hbp heB hR (by omega) hcharge hprice hW hU

/-
Set E = C(x) + sqrt n. Measure savings by comparing z^6 with 2^(3*C(z)).
For factors at most sqrt M allow a multiplier 2^E. Choose M = q*d, q ≤ d,
with d least among factorizations within budget. If d = u*v, u ≤ v, is
equally affordable, then v ≤ q by comparison with (q*u)*v. Thus three
small factors suffice. Otherwise d may use a multiplier 2^(2*E).
-/
lemma product_price {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    complexity (a*b) ≤ complexity a+complexity b :=
  ((Reachable.complexity ha).mul (Reachable.complexity hb)).complexity_le

lemma join_price {a b c s t : ℕ} (ha : a^6 ≤ 2^(3*complexity a+s))
    (hb : b^6 ≤ 2^(3*complexity b+t)) (hc : complexity a+complexity b ≤ c) :
    (a*b)^6 ≤ 2^(3*c+(s+t)) := by
  rw [mul_pow]
  apply (Nat.mul_le_mul ha hb).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma sorted_price {a b m c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (he : a*b=m)
    (hc : complexity a+complexity b ≤ c) :
    ∃ d q : ℕ, 2 ≤ q ∧ q ≤ d ∧ q*d=m ∧ complexity q+complexity d ≤ c := by
  rcases le_total a b with h|h
  · exact ⟨b,a,ha,h,he,hc⟩
  exact ⟨a,b,hb,h,by rw [mul_comm,he],by omega⟩

lemma balance {a b m c E : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (he : a*b=m)
    (hc : complexity a+complexity b ≤ c)
    (small : ∀ z : ℕ, 2 ≤ z → z ∣ m → z^2 ≤ m → z^6 ≤ 2^(3*complexity z+E))
    (large : ∀ z : ℕ, 2 ≤ z → z ∣ m → 2*z ≤ m → m < z^2 →
      (∀ u v : ℕ, 2 ≤ u → u ≤ v → u*v=z → complexity z < complexity u+complexity v) →
        z^6 ≤ 2^(3*complexity z+2*E)) :
    m^6 ≤ 2^(3*c+3*E) := by
  classical
  have h := sorted_price ha hb he hc
  let d := Nat.find h
  obtain ⟨q,hq,hqd,hM,hC⟩ := (show ∃ q, 2 ≤ q ∧ q ≤ d ∧ q*d=m ∧
      complexity q+complexity d ≤ c from Nat.find_spec h)
  have hq2 : q^2 ≤ m := by
    rw [pow_two,← hM]; exact Nat.mul_le_mul_left _ hqd
  have hsq := small q hq ⟨d,hM.symm⟩ hq2
  have hd : d ∣ m := hM ▸ dvd_mul_left d q
  have hbd : 2*d ≤ m := (Nat.mul_le_mul_right d hq).trans_eq hM
  have hsd : d^6 ≤ 2^(3*complexity d+2*E) := by
    by_cases h2 : d^2 ≤ m
    · exact (small d (by omega) hd h2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases hp : ∀ u v : ℕ, 2 ≤ u → u ≤ v → u*v=d → complexity d < complexity u+complexity v
    · exact large d (by omega) hd hbd (by omega) hp
    push Not at hp
    obtain ⟨u,v,hu,huv,he',hc'⟩ := hp
    have hvd : v < d := by
      have h1 := Nat.mul_le_mul_right v hu
      omega
    have hcq := product_price (show 0 < q by omega) (show 0 < u by omega)
    have hqu : d ≤ q*u := by
      by_contra! hlt
      have hmin : ∃ q' : ℕ, 2 ≤ q' ∧ q' ≤ max v (q*u) ∧ q'*(max v (q*u))=m ∧
          complexity q'+complexity (max v (q*u)) ≤ c := by
        have h2 : q*u*v=m := by rw [mul_assoc,he',hM]
        have h3 := Nat.le_mul_of_pos_right q (by omega : 0 < u)
        rcases le_total (q*u) v with hle|hle
        · rw [max_eq_left hle]
          exact ⟨q*u,by omega,hle,h2,by omega⟩
        rw [max_eq_right hle]
        exact ⟨v,by omega,hle,by rw [mul_comm,h2],by omega⟩
      exact (Nat.find_min h (show max v (q*u) < d by omega)) hmin
    have hvq : v ≤ q := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < u)
      rwa [he',mul_comm u q]
    have hsu := small u hu (dvd_trans (show u ∣ d from ⟨v,he'.symm⟩) hd)
      ((Nat.pow_le_pow_left (huv.trans hvq) 2).trans hq2)
    have hsv := small v (by omega) (dvd_trans (show v ∣ d from ⟨u,by rw [mul_comm,he']⟩) hd)
      ((Nat.pow_le_pow_left hvq 2).trans hq2)
    have hh := join_price hsu hsv hc'
    rwa [he',show E+E=2*E by omega] at hh
  have hh := join_price hsq hsd hC
  rwa [hM,show E+2*E=3*E by omega] at hh

-- Convert the cubic bound to base two, keeping the loss from any costly addition.
lemma power17 {z c : ℕ} (hc : z^3 ≤ 3^c) : z^17 ≤ 2^(9*c) := by
  apply (Nat.pow_le_pow_iff_left (show 3 ≠ (0:ℕ) by decide)).mp
  have h0 := Nat.pow_le_pow_left hc 17
  rw [← pow_mul,mul_comm (3:ℕ) 17,pow_mul z,← pow_mul 3,mul_comm c,pow_mul 3] at h0
  rw [← pow_mul 2,show 9*c*3=27*c by omega,pow_mul 2]
  exact h0.trans (Nat.pow_le_pow_left (by decide) _)

lemma add_penalty {x y i j : ℕ} (hx : Reachable x i) (hy : Reachable y j)
    (hs : 2^(i+j) < (x+y)^2) :
    (∃ t : ℕ, x+y=3^t) ∨ 256*(x+y)^17 ≤ 2^(9*(i+j)) := by
  have hc := cube_bound (hx.add hy)
  obtain ⟨_,_,hx0,hi⟩ := hx.dec
  obtain ⟨_,_,hy0,hj⟩ := hy.dec
  by_cases h0 : x+y=3
  · exact .inl ⟨1,by simpa using h0⟩
  right
  have h5 : 5 ≤ x+y := by
    by_contra! h
    have h1 : i+j < 4 := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      exact hs.trans_le ((Nat.pow_le_pow_left (show x+y ≤ 4 by omega) 2).trans (by decide))
    have hh := hc.trans (Nat.pow_le_pow_right (by decide) (show i+j ≤ 3 by omega))
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i+j by omega)
    rcases (show x+y=2 ∨ x+y=4 by omega) with hh'|hh' <;> rw [hh'] at hs hh <;> omega
  have hd : 2^(127*(i+j)) < (x+y)^256 := by
    have h1 := Nat.pow_lt_pow_left hs (show 128 ≠ (0:ℕ) by decide)
    rw [← pow_mul,← pow_mul,show 2*128=(256:ℕ) by decide] at h1
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h1
  have h730 : 730 ≤ x+y := by
    rcases le_total x y with h|h
    · exact near_floor hx hy h h5 hd
    rw [add_comm x y] at h5 hd ⊢
    rw [add_comm i j] at hd
    exact near_floor hy hx h h5 hd
  have hsum := sum_cube hx hy
  rw [show i+j=(i+j-1)+1 by omega,pow_succ' 3] at hsum
  have h17 := power17 (Nat.le_of_mul_le_mul_left hsum (by decide))
  have hscale : (x+y)^17 ≤ 2*(x+y-1)^17 := by
    have hh := Nat.pow_le_pow_left (show 729*(x+y) ≤ 730*(x+y-1) by omega) 17
    rw [mul_pow,mul_pow] at hh
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (729:ℕ)^17)
    rw [← mul_assoc]
    exact hh.trans (Nat.mul_le_mul_right _ (by decide +kernel))
  calc
    _ ≤ 256*(2*2^(9*(i+j-1))) := Nat.mul_le_mul_left _
      (hscale.trans (Nat.mul_le_mul_left _ h17))
    _ = _ := by
      rw [← mul_assoc,show 9*(i+j)=9+9*(i+j-1) by omega,pow_add]
      rfl

-- In a product free of neutral factors, the loss persists unless m is a power of three.
theorem factor_penalty {m c : ℕ} (hm : Reachable m c)
    (hp : ∀ u v a b : ℕ, 2 ≤ u → u*v=m → Reachable u a → (v=1 ∨ Reachable v b) →
      a+b ≤ c → 2^a < u^2) :
    (∃ t : ℕ, m=3^t) ∨ 256*m^17 ≤ 2^(9*c) := by
  induction hm with
  | one => exact .inl ⟨0,rfl⟩
  | @add x y i j hx hy _ _ =>
    obtain ⟨_,_,hx',_⟩ := hx.dec
    obtain ⟨_,_,hy',_⟩ := hy.dec
    exact add_penalty hx hy
      (hp _ 1 _ 0 (by omega : 2 ≤ x+y) (by simp) (hx.add hy) (.inl rfl) (by omega))
  | @mul x y i j hx hy ihx ihy =>
    have h1 := ihx (by
      intro u v a b hu he ha hb hc
      refine hp u (v*y) a (b+j) hu (by rw [← mul_assoc,he]) ha ?_ (by omega)
      rcases hb with rfl|h
      · right; rw [one_mul]; exact hy.le (by omega)
      exact .inr (h.mul hy))
    have h2 := ihy (by
      intro u v a b hu he ha hb hc
      refine hp u (v*x) a (b+i) hu (by rw [← mul_assoc,he,mul_comm]) ha ?_ (by omega)
      rcases hb with rfl|h
      · right; rw [one_mul]; exact hx.le (by omega)
      exact .inr (h.mul hx))
    rcases h1 with ⟨p,hp'⟩|h1
    · rcases h2 with ⟨q,hq'⟩|h2
      · exact .inl ⟨p+q,by rw [hp',hq',pow_add]⟩
      right
      rw [mul_pow,mul_left_comm,mul_add,pow_add]
      exact Nat.mul_le_mul (power17 (cube_bound hx)) h2
    right
    rw [mul_pow,← mul_assoc,mul_add,pow_add]
    exact Nat.mul_le_mul h1 (power17 (cube_bound hy))

lemma strong_barrier {z P : ℕ} (hz : 2 ≤ z) (hp : 0 < P)
    (he : 2^(3*complexity z)*P < z^6)
    (hn : ∀ u v : ℕ, 2 ≤ u → u*v=z → complexity u+complexity v ≤ complexity z →
      2^complexity u < u^2) :
    (∃ t : ℕ, z=3^t) ∨ 256*P^3 < z := by
  have hsave : 2^complexity z < z^2 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
    rw [← pow_mul,mul_comm (complexity z),← pow_mul z]
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) he
  have ht := factor_penalty (Reachable.complexity (show 0 < z by omega)) (by
    intro u v a b hu hm ha hb hc
    have h1 := ha.complexity_le
    rcases hb with rfl|h
    · rw [mul_one] at hm
      subst u
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hsave
    have h2 := h.complexity_le
    obtain ⟨_,_,hv,_⟩ := h.dec
    have h3 := ((Reachable.complexity (by omega : 0 < u)).mul (Reachable.complexity (by omega : 0 < v))).complexity_le
    rw [hm] at h3
    rw [show a=complexity u by omega]
    exact hn u v hu hm (by omega))
  rcases ht with h|h
  · exact .inl h
  right
  have hh := Nat.pow_lt_pow_left he (show (3:ℕ) ≠ 0 by decide)
  rw [mul_pow,← pow_mul 2,show 3*complexity z*3=9*complexity z by omega,← pow_mul z,
    show 6*3=(17:ℕ)+1 by decide,pow_succ] at hh
  apply (Nat.mul_lt_mul_left (by positivity : 0 < z^17)).mp
  rw [← mul_assoc,mul_comm _ 256]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h) hh

lemma primitive_gap {z P : ℕ} (hz : 3 < z) (hp : 0 < P)
    (hg : 2^(3*complexity z)*P < z^6)
    (h : ∀ u v : ℕ, 2 ≤ u → u ≤ v → u*v=z → complexity z < complexity u+complexity v) :
    256*P^3 < z := by
  have hh := strong_barrier (show 2 ≤ z by omega) hp hg (by
    intro u v hu he hc
    have hv : 2 ≤ v := by
      by_contra! h0
      rcases (show v=0 ∨ v=1 by omega) with rfl|rfl
      · rw [mul_zero] at he; omega
      rw [mul_one] at he
      rw [he,complexity_one] at hc
      omega
    rcases le_total u v with h0|h0
    · exact (hc.not_gt (h u v hu h0 he)).elim
    have := h v u hv h0 (by rw [mul_comm,he])
    omega)
  rcases hh with ⟨t,ht⟩|hh
  · have ht2 : 1 < t := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
      rw [pow_one,← ht]; exact hz
    have ha := h 3 (3^(t-1)) (by decide)
      (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ t-1 by omega))
      (by rw [← pow_succ',Nat.sub_add_cancel (by omega)]; exact ht.symm)
    have hb := cube_bound (Reachable.complexity (by omega : 0 < z))
    rw [ht,← pow_mul] at hb
    have hc := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hb
    have hd := (Reachable.self 3 (by decide)).complexity_le
    have he := (Reachable.pow 3 (t-1) (by decide) (by omega)).complexity_le
    rw [ht] at ha
    omega
  exact hh

-- Any violating modulus is so large that the original gap x+1 is exactly the remainder.
lemma savings_size {z P : ℕ} (hz : 2 ≤ z)
    (he : 2^(3*complexity z)*P < z^6) : P^3 < z := by
  have hc := cube_bound (Reachable.complexity (by omega : 0 < z))
  have hc' := power17 hc
  have hh := Nat.pow_lt_pow_left he (show (3:ℕ) ≠ 0 by decide)
  rw [mul_pow,← pow_mul 2,show 3*complexity z*3=9*complexity z by omega,← pow_mul z,
    show 6*3=(17:ℕ)+1 by decide,pow_succ] at hh
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc') hh)

lemma budget_size {z E : ℕ} (hz : 2 ≤ z)
    (he : 2^(3*complexity z+E) < z^6) : 2^(3*E) < z := by
  rw [pow_add] at he
  rw [mul_comm 3,pow_mul]
  exact savings_size hz he

lemma total_gain {n M c E : ℕ} (hm : 4096*2^n ≤ 4097*M)
    (hc : c+E < 2*n) : 2^(3*c+3*E) < M^6 := by
  have h := Nat.pow_le_pow_left hm 6
  rw [mul_pow,mul_pow,← pow_mul] at h
  have h0 : 2^(3*c+3*E+2) ≤ 2^(n*6) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at h0
  by_contra! hnot
  have hh := Nat.mul_le_mul_left (4097^6) hnot
  have : 0 < (2:ℕ)^(3*c+3*E) := by positivity
  omega

lemma small_remainder {n x M z i : ℕ} (hx : Reachable x i)
    (he : x+1+M=2^n) (hd : z ∣ M) (hg : 2^(3*(i+Nat.sqrt n)) < z) :
    2^n%z=x+1 ∧ (M < z^2 → 2^n < z^2) := by
  have hx' : x+1 < z := lt_of_le_of_lt
    ((plus_one hx).trans (Nat.pow_le_pow_right (by decide) (by omega))) hg
  obtain ⟨q,rfl⟩ := hd
  constructor
  · rw [← he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx']
  intro hM
  rw [pow_two] at hM ⊢
  have hq := Nat.lt_of_mul_lt_mul_left hM
  have h0 := Nat.mul_le_mul_left z (show q+1 ≤ z by omega)
  rw [mul_add,mul_one] at h0
  omega

lemma three_sqrt {n : ℕ} (hn : 207 ≤ n) : 3*n ≤ 2^(3*Nat.sqrt n) := by
  have h0 := Nat.sqrt_le_sqrt hn
  rw [show Nat.sqrt 207=14 by decide +kernel] at h0
  have ha : 3 ≤ 2^Nat.sqrt n := (show 3 ≤ (2:ℕ)^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hb := Nat.lt_succ_sqrt n
  have hc : n ≤ (2^Nat.sqrt n)^2 := by
    rw [pow_two]
    exact hb.le.trans (Nat.mul_le_mul (Nat.lt_two_pow_self) (Nat.lt_two_pow_self))
  exact (Nat.mul_le_mul ha hc).trans_eq (by rw [mul_comm (3:ℕ),pow_mul]; ring)

lemma mixed_required {n z v R : ℕ} (hn : 207 ≤ n) (hr : 2^n%z=R) (hv : R=2^v)
    (hz : R*2^(3*Nat.sqrt n) < z) (hl : z < 2^n) :
    ∀ a b : ℕ, 2^a*3^b ≠ z := by
  intro a b h
  have hmod := (Nat.mod_lt (2^n) (show 0 < z by omega))
  have hv' : v < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hd : z ∣ 2^n-2^v := by
    rw [← hv,← hr]
    exact Nat.dvd_sub_mod _
  have h3 := three_part hv' ((show 3^b ∣ z by rw [← h]; exact dvd_mul_left _ _).trans hd)
  have ha : a < n := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^b)) (by omega)
  have h2 : 2^a ∣ 2^v := by
    have h2' : 2^a ∣ 2^n := pow_dvd_pow _ ha.le
    exact (Nat.dvd_sub_iff_right (Nat.pow_le_pow_right (by decide) hv'.le) h2').mp
      ((show 2^a ∣ z by rw [← h]; exact dvd_mul_right _ _).trans hd)
  have hh := Nat.mul_le_mul (Nat.le_of_dvd (by positivity) h2) (h3.trans (three_sqrt hn))
  rw [h,← hv] at hh
  exact hz.not_ge hh

-- For a fixed modulus a first violation must set a record in the appropriate range.
lemma high_base {R n z w : ℕ} (hr : 2 ≤ R) (hw : 1 ≤ w)
    (hz : ((R*2^Nat.sqrt n)^w)^3 < z) : R*2^(3*Nat.sqrt n) < z := by
  have h0 : 0 < R := by omega
  have h1 := Nat.pow_le_pow_right (by positivity : 0 < R*2^Nat.sqrt n) hw
  rw [pow_one] at h1
  apply lt_of_le_of_lt _ ((Nat.pow_le_pow_left h1 3).trans_lt hz)
  rw [mul_pow,mul_comm 3 (Nat.sqrt n),pow_mul]
  exact Nat.mul_le_mul_right _ (by simpa only [pow_one] using
    (Nat.pow_le_pow_right h0 (by decide : 1 ≤ 3)))

lemma record_min {z w : ℕ} (P : ℕ → Prop) (hp : ∀ j, P j → z < 2^j)
    (hz : 2 ≤ z) (hw : 1 ≤ w)
    (hn : ∃ m, 207 ≤ m ∧ m%2=1 ∧ P m ∧ 2 ≤ 2^m%z ∧
      2^(3*complexity z)*(2^m%z*2^Nat.sqrt m)^w < z^6) :
    ∃ m, 207 ≤ m ∧ m%2=1 ∧ P m ∧ 2 ≤ 2^m%z ∧
      2^(3*complexity z)*(2^m%z*2^Nat.sqrt m)^w < z^6 ∧
      ((2^m%z*2^Nat.sqrt m)^w)^3 < z ∧
      (∀ a b v : ℕ, 2^a*3^b=z → 2^m%z ≠ 2^v) ∧
      (∀ j : ℕ, 207 ≤ j → j < m → j%2=1 → P j → 2 ≤ 2^j%z →
        2^m%z*2^Nat.sqrt m < 2^j%z*2^Nat.sqrt j) := by
  classical
  let m := Nat.find hn
  obtain ⟨hm,ho,hm',hr,he⟩ := (show 207 ≤ m ∧ m%2=1 ∧ P m ∧ 2 ≤ 2^m%z ∧
      2^(3*complexity z)*(2^m%z*2^Nat.sqrt m)^w < z^6 from Nat.find_spec hn)
  have hs := savings_size hz he
  refine ⟨m,hm,ho,hm',hr,he,hs,?_,?_⟩
  · intro a b v h hR
    exact mixed_required hm rfl hR (high_base hr hw hs) (hp m hm') a b h
  intro j hj hjm hj' hP hR
  by_contra! h
  exact Nat.find_min hn (show j < m from hjm)
    ⟨hj,hj',hP,hR,lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) he⟩

lemma remove_neutral {u v z n : ℕ} (hu : 2 ≤ u) (hm : u*v=z)
    (hc : complexity u+complexity v ≤ complexity z) (hprice : u^2 ≤ 2^complexity u)
    (hr : 2 ≤ 2^n%z) (hg : 2^(3*complexity z)*(2^n%z*2^Nat.sqrt n) < z^6) :
    2 ≤ v ∧ v < z ∧ 2^n%v=2^n%z ∧
      2^(3*complexity v)*(2^n%v*2^Nat.sqrt n) < v^6 := by
  let S := 2^n%z*2^Nat.sqrt n
  have h1 : u^6 ≤ 2^(3*complexity u) := by
    have hh := Nat.pow_le_pow_left hprice 3
    rwa [← pow_mul,← pow_mul,mul_comm (complexity u)] at hh
  have hv : 2^(3*complexity v)*S < v^6 := by
    by_contra! h
    have h' := Nat.mul_le_mul h1 h
    rw [← mul_pow,hm,← mul_assoc,← pow_add] at h'
    apply hg.not_ge
    exact h'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hs : 2^n%z ≤ S := Nat.le_mul_of_pos_right _ (by positivity)
  have hv' : 2 ≤ v := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show v ≤ 1 by omega) 6
    rw [one_pow] at hh
    have : S ≤ 2^(3*complexity v)*S := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hs' := savings_size hv' hv
  have hp : 0 < S := by omega
  have hlt : 2^n%z < v := lt_of_le_of_lt hs (lt_of_le_of_lt
    (by simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)) hs')
  have hmod : 2^n%v=2^n%z := by
    have hd : v ∣ z := by rw [← hm]; exact dvd_mul_left _ _
    exact (Nat.mod_mod_of_dvd _ hd).symm.trans (Nat.mod_eq_of_lt hlt)
  have h2 := Nat.mul_le_mul_right v hu
  exact ⟨hv',by omega,hmod,by rw [hmod]; exact hv⟩

-- Minimize the small modulus as well. A neutral factor would give a smaller violation.
theorem short_divisor (h1 : H1) {z n : ℕ} (hz : 2 ≤ z) (hn : 207 ≤ n)
    (ho : n%2=1) (hl : z^2 < 2^n) (hr : 2 ≤ 2^n%z) :
    z^6 ≤ 2^(3*complexity z)*(2^n%z*2^Nat.sqrt n) := by
  classical
  by_contra! hi
  let bad (d : ℕ) := 2 ≤ d ∧ ∃ m : ℕ, 207 ≤ m ∧ m%2=1 ∧ d^2 < 2^m ∧ 2 ≤ 2^m%d ∧
    2^(3*complexity d)*(2^m%d*2^Nat.sqrt m)^1 < d^6
  have hex : ∃ d, bad d := ⟨z,hz,n,hn,ho,hl,hr,by rwa [pow_one]⟩
  let d := Nat.find hex
  obtain ⟨hd,hm⟩ := (show bad d from Nat.find_spec hex)
  obtain ⟨m,hM,hodd,hlt,hrem,hcost,hsize,hmix,hprev⟩ :=
    record_min (w:=1) (fun j => d^2 < 2^j) (by
      intro j hj
      exact lt_of_le_of_lt (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)) hj)
      hd le_rfl hm
  rw [pow_one] at hsize hcost
  have hpaid : ∀ u v : ℕ, 2 ≤ u → u*v=d → complexity u+complexity v ≤ complexity d →
      2^complexity u < u^2 := by
    intro u v hu he hc
    by_contra! h
    obtain ⟨hv,hvd,hr',hg⟩ := remove_neutral hu he hc h hrem hcost
    exact Nat.find_min hex hvd ⟨hv,m,hM,hodd,(Nat.pow_le_pow_left hvd.le 2).trans_lt hlt,
      hr'.symm ▸ hrem,by rwa [pow_one]⟩
  have hp : 0 < 2^m%d*2^Nat.sqrt m := Nat.mul_pos (by omega) (by positivity)
  exact hcost.not_ge (h1 d m hd hM hodd hlt hrem hsize (strong_barrier hd hp hcost hpaid)
    hmix hprev hpaid)

theorem long_divisor (h2 : H2) {z n : ℕ} (hz : 2 ≤ z) (hn : 207 ≤ n)
    (ho : n%2=1) (hl : 2*z < 2^n ∧ 2^n < z^2) (hr : 2 ≤ 2^n%z)
    (hs : ∀ u v : ℕ, 2 ≤ u → u ≤ v → u*v=z → complexity z < complexity u+complexity v) :
    z^6 ≤ 2^(3*complexity z)*(2^n%z*2^Nat.sqrt n)^2 := by
  by_contra! h
  obtain ⟨m,hM,hodd,hlt,hrem,hcost,hsize,hmix,hprev⟩ :=
    record_min (w:=2) (fun j => 2*z < 2^j ∧ 2^j < z^2) (by
      intro j hj
      exact lt_of_le_of_lt (by omega) hj.1) hz (by decide) ⟨n,hn,ho,hl,hr,h⟩
  have h3 : 3 < z := by
    have h4 := Nat.sqrt_le_sqrt hM
    rw [show Nat.sqrt 207=14 by decide +kernel] at h4
    have h5 : 4 ≤ 2^Nat.sqrt m :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ Nat.sqrt m)
    have h6 : 4 ≤ 2^m%z*2^Nat.sqrt m := h5.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h7 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h6 2) 3
    omega
  have hpos : 0 < (2^m%z*2^Nat.sqrt m)^2 := pow_pos (Nat.mul_pos (by omega) (by positivity)) _
  have hbar := primitive_gap h3 hpos hcost hs
  rw [← pow_mul,show 2*3=(6:ℕ) by decide] at hbar
  exact hcost.not_ge (h2 z m hz hM hodd hlt hrem hbar hmix hprev hs)

lemma cover (h1 : H1) (h2 : H2) {x a b c n : ℕ}
    (hn : 207 ≤ n) (ho : n%2=1) (hx : 0 < x) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (he : x+1+a*b=2^n) (hx17 : x^17 < a*b) (hc : complexity a+complexity b ≤ c) :
    2*n ≤ complexity x+c+Nat.sqrt n := by
  let E := complexity x+Nat.sqrt n
  have hx' := Reachable.complexity hx
  have hs0 : (x+1)*2^Nat.sqrt n ≤ 2^E := by
    unfold E
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (plus_one hx')
  by_contra! hlo
  have htotal := total_gain (first_loss (by omega) hx he hx17) (show c+E < 2*n by unfold E; omega)
  apply htotal.not_ge
  refine balance ha hb rfl hc ?_ ?_
  · intro z hz hd hl
    by_contra! h
    obtain ⟨hr,_⟩ := small_remainder hx' he hd (budget_size hz h)
    have hh := short_divisor h1 hz hn ho (by omega) (by omega)
    rw [hr] at hh
    rw [pow_add] at h
    exact h.not_ge (hh.trans (Nat.mul_le_mul_left _ hs0))
  intro z hz hd h2z hl hp
  by_contra! h
  have hs := budget_size hz h
  obtain ⟨hr,hh⟩ := small_remainder hx' he hd (lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (by unfold E; omega)) hs)
  have hg := long_divisor h2 hz hn ho ⟨by omega,hh hl⟩ (by omega) hp
  rw [hr] at hg
  rw [pow_add,mul_comm 2 E,pow_mul 2 E] at h
  exact h.not_ge (hg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs0 2)))

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 n x r y w hn ho hx hr hw hs he hx17 hr14 _ _
  dsimp only
  intro _ hprice _ _ _ _ p q b c _ _ _ _ _ _ _ _ _ _
  by_contra! h
  have hn' := exponent_bound hn ho (Reachable.complexity hx) (Reachable.complexity hr)
    (Reachable.complexity (by omega : 0 < y)) (Reachable.complexity (by omega : 0 < w))
    hs he hx17 hr14 h
  have hcost : complexity (r+y)+complexity w ≤ complexity r+complexity y+complexity w := by
    rw [hprice]
  have hh := cover h1 h2 hn' ho hx (by omega : 2 ≤ r+y) hw he hx17 hcost
  omega

end OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1_H2_R1
