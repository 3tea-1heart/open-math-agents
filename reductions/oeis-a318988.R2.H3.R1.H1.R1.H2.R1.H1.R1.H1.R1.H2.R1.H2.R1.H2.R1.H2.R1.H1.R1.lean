import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Type

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

-- At index three classify the first factor. The opposite factor rules out the sole row.
def H1 : Prop :=
  ∀ C : Finset ℕ, C.card=9 → (∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V<B →
  ∀ Y : Finset ℕ, Y.card=12 → 3∈Y → Disjoint C Y →
    (∀ q ∈ Y, q.Prime ∧ 2<q ∧ q≤239) →
    2*400000000000000*(∏ q ∈ Y, (q-1))*240 ≤
      400000000000001*(∏ q ∈ Y,q)*241 →
    5 ∈ C → 7 ∈ C →
    ({3,5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ) ⊆ C ∪ Y →
  ∀ (g : ℕ) (s : ℤ), g ∣ B →
    ((s=1 ∧ g%4=1 ∧ (∀ q ∈ Y, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2+2*g) 0)) ∨
     (s= -1 ∧ g%4=3 ∧ (∀ q ∈ Y, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2) (2*g)))) →
  ∀ a : ℕ, a ∣ B →
    (∃ x h : ZMod 8,
      (x=2 ∨ x=6) ∧ x+(x+s)=(a : ZMod 8)*h^2) →
    (∀ p ∈ C ∪ Y, ∃ x l h : ZMod p,
      x-s=(g : ZMod p)*l^2 ∧ x+(x+s)=(a : ZMod p)*h^2 ∧
      (p∈C → (x-s)*(x+(x+s))^2=0) ∧ (p∈Y → (x+s)*(x+(x-s))^2=0)) →
    C={5,7,11,13,17,31,41,73,83} ∧
      Y={3,19,23,29,37,43,47,53,61,67,71,79} ∧ g=4223123 ∧ s= -1

-- Only the first factor is needed for the eleven other prime indices.
def H2 : Prop :=
  ∀ C : Finset ℕ, C.card=9 → (∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V<B →
  ∀ Y : Finset ℕ, Y.card=12 → 3∈Y → Disjoint C Y →
    (∀ q ∈ Y, q.Prime ∧ 2<q ∧ q≤239) →
    2*400000000000000*(∏ q ∈ Y, (q-1))*240 ≤
      400000000000001*(∏ q ∈ Y,q)*241 →
    5 ∈ C → 7 ∈ C →
    ({3,5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ) ⊆ C ∪ Y →
  ∀ (g : ℕ) (s : ℤ), g ∣ B →
    ((s=1 ∧ g%4=1 ∧ (∀ q ∈ Y, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2+2*g) 0)) ∨
     (s= -1 ∧ g%4=3 ∧ (∀ q ∈ Y, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2) (2*g)))) →
  ∀ j a : ℕ, 5 ≤ 2*j+1 → (2*j+1).Prime → 2*j+1 ≤ 41 →
    a ∣ B →
    (∃ x h : ZMod 8,
      let z := Nat.rec (motive := fun _ => ZMod 8 × ZMod 8) (1,0)
        (fun _ z => (z.1*x+(x^2-1)*z.2, z.1+x*z.2)) j
      (x=2 ∨ x=6) ∧ z.1+(x+s)*z.2=(a : ZMod 8)*h^2) →
    (∀ p ∈ C ∪ Y, ∃ x l h : ZMod p,
      let z := Nat.rec (motive := fun _ => ZMod p × ZMod p) (1,0)
        (fun _ z => (z.1*x+(x^2-1)*z.2, z.1+x*z.2)) j
      let F := z.1+(x+s)*z.2
      let G := z.1+(x-s)*z.2
      x-s=(g : ZMod p)*l^2 ∧ F=(a : ZMod p)*h^2 ∧
      (p∈C → (x-s)*F^2=0) ∧ (p∈Y → (x+s)*G^2=0)) → False

lemma orbitBound {X : Type*} [Fintype X] (f : X → X) (x : X) (n : ℕ)
    (pr : n.Prime) (cycle : f^[n] x = x) (moved : f x ≠ x) :
    n ≤ Fintype.card X := by
  let _ : Fact n.Prime := ⟨pr⟩
  have he : Function.minimalPeriod f x = n :=
    Function.minimalPeriod_eq_prime (f := f) (x := x) (p := n) cycle moved
  rw [← he]
  exact Function.minimalPeriod_le_card

open Function in
lemma reflectOrbit {X : Type*} (f r : X → X) (x : X) (j : ℕ)
    (rx : r x = x) (rf : ∀ t, f (r (f t)) = r t)
    (mid : f (f^[j] x) = r (f^[j] x)) : f^[2*j+1] x = x := by
  have cancel : ∀ i : ℕ, f^[i] (r (f^[i] x)) = r x := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply, iterate_succ_apply', rf, ih]
  rw [show 2*j+1 = j+(j+1) by rw [two_mul, Nat.add_assoc],
    iterate_add_apply, iterate_succ_apply', mid, cancel, rx]

lemma reduceZero (p : ℕ) (a : ℤ) (h : (p : ℤ) ∣ a) :
    (a : ZMod p) = 0 := by
  obtain ⟨z,rfl⟩ := h
  rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

lemma card_mod {X : Type*} [Fintype X] (f : X → X) (n : ℕ) (pr : n.Prime)
    (cycle : ∀ x, f^[n] x = x) [DecidableEq X] :
    n ∣ Fintype.card X - (Finset.univ.filter (fun x => f x = x)).card := by
  let _ : Fact n.Prime := ⟨pr⟩
  let g : Function.End X := f
  have hg : g ^ n ^ (1 : ℕ) = 1 := by
    rw [pow_one]
    change f^[n] = id
    exact funext cycle
  have h := Equiv.Perm.card_fixedPoints_modEq (f := g) (p := n) (n := 1) hg
  have hcard : Fintype.card (Function.fixedPoints f) =
      (Finset.univ.filter (fun x => f x = x)).card := by
    apply Fintype.card_of_subtype (p := fun x => x ∈ Function.fixedPoints f)
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.mem_fixedPoints_iff]
  rw [← hcard]
  exact h.symm.dvd'

lemma tulipExpansion (b : ℕ → ℤ) (t : ℤ)
    (zero : b 0 = 1) (one : b 1 = 2*t+3)
    (step : ∀ i, b (i+2) = 2*(t+1)*b (i+1) - b i) (j : ℕ) :
    t^2 ∣ 3*b j - (2*(j : ℤ)+1)*(3 + (j : ℤ)*((j : ℤ)+1)*t) := by
  let P (i : ℕ) := (2*(i : ℤ)+1)*(3 + (i : ℤ)*((i : ℤ)+1)*t)
  let C (i : ℕ) := 2*(2*(i : ℤ)+3)*((i : ℤ)+1)*((i : ℤ)+2)
  have aux (i : ℕ) : (t^2 ∣ 3*b i - P i) ∧ (t^2 ∣ 3*b (i+1) - P (i+1)) := by
    induction i with
    | zero =>
      constructor
      · exact ⟨0, by simp [P, zero]⟩
      · change t^2 ∣ 3*b 1 - P 1
        exact ⟨0, by rw [one]; simp only [P, Nat.cast_one]; ring⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨x, hx⟩ := ih.1
      obtain ⟨y, hy⟩ := ih.2
      change t^2 ∣ 3*b (i+2) - P (i+2)
      refine ⟨2*(t+1)*y - x + C i, ?_⟩
      calc
        _ = 2*(t+1)*(3*b (i+1) - P (i+1)) - (3*b i - P i) + t^2*C i := by
          rw [step i]
          simp only [P, C, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          ring
        _ = _ := by rw [hx, hy]; ring
  exact (aux j).1

lemma otherDivisor {A : ℤ} {n : ℕ} (big : (n : ℤ) < A) (hn : 1 < n)
    (nosq : ¬ (n : ℤ)^2 ∣ A) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ A ∧ p ≠ n := by
  have ha : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg (by omega)
  have gr : n < A.natAbs := by omega
  by_cases divides : n ∣ A.natAbs
  · obtain ⟨k,hk⟩ := divides
    have ne : k≠1 := by intro h; rw [h,mul_one] at hk; omega
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd ne
    have div : p ∣ A.natAbs := by rw [hk]; exact dvd_mul_of_dvd_right dp _
    refine ⟨p,hp,?_,?_⟩
    · rw [← ha]
      exact_mod_cast div
    · intro e
      subst p
      have twice : n^2 ∣ A.natAbs := by
        rw [hk,pow_two]
        exact mul_dvd_mul (dvd_refl n) dp
      apply nosq
      rw [← ha]
      exact_mod_cast twice
  · obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show A.natAbs ≠ 1 by omega)
    refine ⟨p,hp,?_,fun e => divides (e ▸ dp)⟩
    rw [← ha]
    exact_mod_cast dp

lemma jointRatio (C Y : Finset ℕ) (sep : Disjoint C Y)
    (yp : ∀ q ∈ Y, 2<q)
    (lo : 2*(∏ p ∈ C, (p-1)) < (∏ p ∈ C,p))
    (hi : 2*400000000000000*(∏ q ∈ Y, (q-1))*240 ≤
      400000000000001*(∏ q ∈ Y,q)*241) :
    960*400000000000000*(∏ p ∈ C ∪ Y,(p-1)) <
      241*400000000000001*(∏ p ∈ C ∪ Y,p) := by
  have pos : 0 < 2*400000000000000*(∏ q ∈ Y, (q-1))*240 := by
    have py : 0 < ∏ q ∈ Y, (q-1) := Finset.prod_pos fun q h => by have := yp q h; omega
    exact Nat.mul_pos (Nat.mul_pos (by decide) py) (by decide)
  rw [prod_union sep,prod_union sep]
  calc
    _ = 2*(∏ p ∈ C, (p-1))*(2*400000000000000*(∏ q ∈ Y, (q-1))*240) := by ring
    _ < (∏ p ∈ C,p)*(2*400000000000000*(∏ q ∈ Y, (q-1))*240) :=
      Nat.mul_lt_mul_of_pos_right lo pos
    _ ≤ (∏ p ∈ C,p)*(400000000000001*(∏ q ∈ Y,q)*241) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

lemma nineteen (T : Finset ℕ) (card : T.card=19)
    (hp : ∀ p ∈ T, p.Prime ∧ 2<p) :
    (241*400000000000001*85*171)*(∏ p ∈ T,p) ≤
      (960*400000000000000*84*170)*(∏ p ∈ T,(p-1)) := by
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71}
  have v := OMA.R_oeis_a318988_R2_H3_R1.exchange (fun p => p) (fun p => p-1) T S
      (by rw [card]; decide) (fun p _ => Nat.sub_le _ _) (by
        intro p hpT out q hq _
        have pri := hp p hpT
        have h1 : 71 ≤ p := by
          by_contra! h
          have e : ∀ z : Fin 71, z.val.Prime → 2<z.val → z.val ∈ S := by decide
          exact out (e ⟨p,h⟩ pri.1 pri.2)
        have h2 : q ≤ 71 := by simp [S] at hq; omega
        have h3 : 0 < q := by
          by_contra! h0
          have h : q=0 := by omega
          subst q
          exact (show 0 ∉ S by decide) hq
        have h : p*(q-1)+p=(p-1)*q+q := by
          rw [← Nat.mul_succ,← Nat.succ_mul,show (q-1).succ=q by omega,
            show (p-1).succ=p by omega]
        omega)
  have comp : (241*400000000000001*85*171)*(∏ q ∈ S,q) ≤
      (960*400000000000000*84*170)*(∏ q ∈ S,(q-1)) := by decide
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ q ∈ S,(q-1) by decide)
  calc
    _ = (241*400000000000001*85*171)*((∏ p ∈ T,p)*(∏ q ∈ S,(q-1))) := by ac_rfl
    _ ≤ (241*400000000000001*85*171)*((∏ p ∈ T,(p-1))*(∏ q ∈ S,q)) :=
      Nat.mul_le_mul_left _ v
    _ = ((241*400000000000001*85*171)*(∏ q ∈ S,q))*(∏ p ∈ T,(p-1)) := by ac_rfl
    _ ≤ ((960*400000000000000*84*170)*(∏ q ∈ S,(q-1)))*(∏ p ∈ T,(p-1)) :=
      Nat.mul_le_mul_right _ comp
    _ = _ := by ac_rfl

lemma forbiddenPair (T : Finset ℕ) (card : T.card=21)
    (hp : ∀ p ∈ T, p.Prime ∧ 2<p)
    (h : 960*400000000000000*(∏ p ∈ T,(p-1)) < 241*400000000000001*(∏ p ∈ T,p))
    (p q : ℕ) (pm : p∈T) (qm : q∈T) (ne : p ≠ q)
    (a : 85≤p) (b : 171≤q) : False := by
  let S := (T.erase p).erase q
  have mq := Finset.mem_erase.mpr ⟨ne.symm,qm⟩
  have size : S.card=19 := by
    unfold S
    rw [card_erase_of_mem mq,card_erase_of_mem pm,card]
  have sub : ∀ r ∈ S, r.Prime ∧ 2<r := fun r hr =>
    hp r (mem_of_mem_erase (mem_of_mem_erase hr))
  have vv := nineteen S size sub
  have ap : 84*p ≤ 85*(p-1) := by omega
  have bq : 170*q ≤ 171*(q-1) := by omega
  rw [← Finset.mul_prod_erase T (fun r => r-1) pm,
      ← Finset.mul_prod_erase T (fun r => r) pm,
      ← Finset.mul_prod_erase (T.erase p) (fun r => r-1) mq,
      ← Finset.mul_prod_erase (T.erase p) (fun r => r) mq] at h
  apply (not_le_of_gt h)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 85*171*84*170)
  have both := Nat.mul_le_mul vv (Nat.mul_le_mul ap bq)
  simpa only [S,mul_comm,mul_left_comm,mul_assoc] using both

lemma firstOptions {n p : ℕ} (hn : 43 ≤ n) (no : Odd n)
    (hp : 2<p) (po : Odd p) (good : (n ∣ p-1) ∨ (n ∣ p+1)) :
    p=2*n-1 ∨ p=2*n+1 ∨ 171≤p := by
  obtain ⟨a,ha⟩ := no
  obtain ⟨b,hb⟩ := po
  by_cases hk : 171 ≤ p
  · exact Or.inr (Or.inr hk)
  have multiple : ∀ m : ℕ, 0 < m → m ≤ 171 → (n ∣ m) → m%2=0 → m=2*n := by
    rintro m ml mh ⟨k,e⟩ ev
    have le : k<4 := by
      by_contra! h
      have := Nat.mul_le_mul hn h
      omega
    have l : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases l with rfl|rfl|rfl|rfl <;> omega
  rcases good with h|h
  · have := multiple (p-1) (by omega) (by omega) h (by omega)
    omega
  · have := multiple (p+1) (by omega) (by omega) h (by omega)
    omega

lemma sortedLower {n p q : ℕ} (hn : 43 ≤ n) (np : n.Prime)
    (pp : p.Prime) (qp : q.Prime) (hp : 2<p) (lt : p<q)
    (gp : n ∣ p-1 ∨ n ∣ p+1) (gq : n ∣ q-1 ∨ n ∣ q+1) :
    85 ≤ p ∧ 171 ≤ q := by
  have on := np.odd_of_ne_two (by omega)
  have lp := firstOptions hn on hp (pp.odd_of_ne_two (by omega)) gp
  have lq := firstOptions hn on (show 2<q by omega) (qp.odd_of_ne_two (by omega)) gq
  have far : ∀ r : ℕ, r.Prime → 3<r → ¬ 3 ∣ r := by
    intro r hr hr3 dvd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp dvd
    omega
  have h1 := far n np (by omega)
  have h2 := far p pp (by omega)
  have h3 := far q qp (by omega)
  refine ⟨by omega,?_⟩
  by_contra! h
  have ep : p=2*n-1 := by omega
  have eq : q=2*n+1 := by omega
  by_cases r : n%3=1
  · exact h3 ⟨2*(n/3)+1,by omega⟩
  · exact h2 ⟨2*(n/3)+1,by omega⟩

lemma tulipRatioLe (T S : Finset ℕ) (size : T.card ≤ S.card)
    (ht : ∀ p ∈ T, 2 < p) (hs : ∀ q ∈ S, 2 < q)
    (ord : ∀ p ∈ T, p ∉ S → ∀ q ∈ S, q ∉ T → q ≤ p)
    (comp : 241*400000000000001*(∏ q ∈ S,q) ≤
      960*400000000000000*(∏ q ∈ S,(q-1))) :
    241*400000000000001*(∏ p ∈ T,p) ≤
      960*400000000000000*(∏ p ∈ T,(p-1)) := by
  have v := OMA.R_oeis_a318988_R2_H3_R1.exchange (fun p => p) (fun p => p-1) T S
    size (fun p _ => Nat.sub_le _ _) (by
      intro p pm po q qm qo
      have p2 := ht p pm
      have q2 := hs q qm
      have qp := ord p pm po q qm qo
      have e : p*(q-1)+p=(p-1)*q+q := by
        rw [← Nat.mul_succ, ← Nat.succ_mul, show (q-1).succ=q by omega,
          show (p-1).succ=p by omega]
      omega)
  have pos : 0 < ∏ q ∈ S, (q-1) :=
    Finset.prod_pos fun q hq => by have := hs q hq; omega
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 241*400000000000001*((∏ p ∈ T,p)*(∏ q ∈ S,(q-1))) := by ac_rfl
    _ ≤ 241*400000000000001*((∏ p ∈ T,(p-1))*(∏ q ∈ S,q)) :=
      Nat.mul_le_mul_left _ v
    _ = (241*400000000000001*(∏ q ∈ S,q))*(∏ p ∈ T,(p-1)) := by ac_rfl
    _ ≤ (960*400000000000000*(∏ q ∈ S,(q-1)))*(∏ p ∈ T,(p-1)) :=
      Nat.mul_le_mul_right _ comp
    _ = _ := by ac_rfl

set_option maxRecDepth 2048 in
lemma forceSmallPrime (T : Finset ℕ) (card : T.card = 21)
    (hp : ∀ p ∈ T, p.Prime ∧ 2 < p)
    (ratio : 960*400000000000000*(∏ p ∈ T,(p-1)) <
      241*400000000000001*(∏ p ∈ T,p))
    (p : ℕ) (prime : p.Prime) (lower : 2 < p) (upper : p ≤ 47) : p ∈ T := by
  by_contra missing
  let W : Finset ℕ :=
    {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83}
  have initial : ∀ z : Fin 84, z.val.Prime → 2 < z.val → z.val ∈ W := by decide
  have bounds : ∀ q ∈ W, 2 < q ∧ q ≤ 83 := by
    intro q hq
    simp [W] at hq
    omega
  have pm : p ∈ W := initial ⟨p, by omega⟩ prime lower
  have size : (W.erase p).card = 21 := by rw [card_erase_of_mem pm]; decide
  have small : ∀ q ∈ W.erase p, 2 < q :=
    fun q hq => (bounds q (mem_of_mem_erase hq)).1
  apply not_le_of_gt ratio
  refine tulipRatioLe T (W.erase p) (card.trans size.symm).le (fun q hq => (hp q hq).2)
    small ?_ ?_
  · intro x xm xo y ym _
    have y83 := (bounds y (mem_of_mem_erase ym)).2
    by_contra! h
    have xw : x ∈ W := initial ⟨x, by omega⟩ (hp x xm).1 (hp x xm).2
    exact xo (mem_erase.mpr ⟨fun e => missing (e ▸ xm), xw⟩)
  · refine tulipRatioLe (W.erase p) (W.erase 47) (by rw [size]; decide) small
      (fun q hq => (bounds q (mem_of_mem_erase hq)).1) ?_ (by decide)
    intro x xm xo y ym yo
    have xe : x = 47 := by
      by_contra h
      exact xo (mem_erase.mpr ⟨h, mem_of_mem_erase xm⟩)
    have ye : y = p := by
      by_contra h
      exact yo (mem_erase.mpr ⟨h, mem_of_mem_erase ym⟩)
    omega

lemma mandatory14 (T : Finset ℕ) (card : T.card = 21)
    (hp : ∀ p ∈ T, p.Prime ∧ 2 < p)
    (ratio : 960*400000000000000*(∏ p ∈ T,(p-1)) <
      241*400000000000001*(∏ p ∈ T,p)) :
    ({3,5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ) ⊆ T := by
  have ok : ∀ p ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ),
      p.Prime ∧ 2 < p ∧ p ≤ 47 := by decide
  intro p pm
  obtain ⟨pr, lo, hi⟩ := ok p pm
  exact forceSmallPrime T card hp ratio p pr lo hi

open Nat Finset in
lemma tulip57 (C : Finset ℕ) (size : C.card = 9)
    (cp : ∀ p ∈ C, p.Prime ∧ 5 ≤ p)
    (ratio : 2 * (∏ p ∈ C, (p-1)) < ∏ p ∈ C, p) :
    5 ∈ C ∧ 7 ∈ C := by
  let S : Finset ℕ := {5,7,11,13,17,19,23,29,31,37}
  have tab : ∀ i : Fin 38, i.val.Prime → 5 ≤ i.val → i.val ∈ S := by decide
  have force : ∀ t : ℕ, t = 5 ∨ t = 7 → t ∈ C := by
    intro t ht
    by_contra miss
    have mem : t ∈ S := by rcases ht with rfl | rfl <;> decide
    let F := S.erase t
    have card : C.card ≤ F.card := by
      have h := Finset.card_erase_add_one mem
      have hs : S.card = 10 := by decide
      unfold F
      omega
    have low : ∀ p ∈ F, 0 < p ∧ p ≤ 37 := by
      intro p hp
      have h := Finset.mem_of_mem_erase hp
      simp [S] at h
      omega
    have cmp := OMA.R_oeis_a318988_R2_H3_R1.exchange
      (fun p => p) (fun p => p-1) C F card (fun p _ => Nat.sub_le _ _) (by
        intro q hq hn p hp _
        have high : 37 < q := by
          by_contra! h
          apply hn
          refine Finset.mem_erase.mpr ⟨?_, tab ⟨q, by omega⟩ (cp q hq).1 (cp q hq).2⟩
          intro eq
          exact miss (eq ▸ hq)
        have small := low p hp
        have cross : q*(p-1)+q = (q-1)*p+p := by
          rw [← Nat.mul_succ, ← Nat.succ_mul,
            show (p-1).succ = p by omega, show (q-1).succ = q by omega]
        omega)
    have rate : (∏ p ∈ F, p) ≤ 2 * (∏ p ∈ F, (p-1)) := by
      unfold F
      rcases ht with rfl | rfl <;> decide
    have pos : 0 < ∏ p ∈ F, p := Finset.prod_pos fun p hp => (low p hp).1
    apply (Nat.mul_lt_mul_of_pos_right ratio pos).not_ge
    calc
      _ ≤ (∏ p ∈ C, p) * (2 * (∏ p ∈ F, (p-1))) := Nat.mul_le_mul_left _ rate
      _ = 2 * ((∏ p ∈ C, p) * (∏ p ∈ F, (p-1))) := by ac_rfl
      _ ≤ 2 * ((∏ p ∈ C, (p-1)) * (∏ p ∈ F, p)) := Nat.mul_le_mul_left _ cmp
      _ = _ := by ac_rfl
  exact ⟨force 5 (Or.inl rfl), force 7 (Or.inr rfl)⟩

lemma tulipMod4 {C : Finset ℕ} {u s A : ℤ} {g w : ℕ}
    (hs : s = 1 ∨ s = -1) (hg : (4 : ℤ) ∣ (g : ℤ)-s)
    (shift : u-s = (g : ℤ)*(w : ℤ)^2) (two : 2 ∉ C)
    (support : C = ((u-s)*A^2).natAbs.primeFactors)
    (hu : 240 ≤ u) (ha : 0 < A) : u % 4 = 2 := by
  have nz : (u-s)*A^2 ≠ 0 :=
    mul_ne_zero (by omega) (pow_ne_zero _ ha.ne')
  have odd : ¬ (2 : ℤ) ∣ (w : ℤ) := by
    intro hd
    have dv : ((2 : ℕ) : ℤ) ∣ (u-s)*A^2 := by
      rw [shift, pow_two (w : ℤ)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _) _
    apply two
    rw [support]
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, Int.natCast_dvd.mp dv, Int.natAbs_ne_zero.mpr nz⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, (w : ℤ) = 2*v+1 := by
    exact ⟨(w : ℤ)/2, by omega⟩
  obtain ⟨k, hk⟩ := hg
  have eq : u-2*s = 4*((g : ℤ)*(v^2+v)+k) := by
    calc
      _ = (u-s)-s := by ring
      _ = 4*((g : ℤ)*(v^2+v)) + ((g : ℤ)-s) := by rw [shift, hv]; ring
      _ = _ := by rw [hk]; ring
  omega

lemma kernelWitness {n : ℤ} {C : Finset ℕ} (big : 1 < n)
    (smooth : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n → p ∈ C) :
    ∃ c v : ℕ, c ∣ (∏ p ∈ C, p) ∧ n = (c : ℤ) * (v : ℤ)^2 := by
  have hn : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (by omega)
  have pos : 0 < n.natAbs := by omega
  obtain ⟨c, v, _, _, h, hc⟩ := Nat.sq_mul_squarefree_of_pos pos
  have eq : n.natAbs = c * v^2 := h.symm.trans (Nat.mul_comm _ _)
  have hd : c ∣ n.natAbs := ⟨v^2, eq⟩
  have sub : c.primeFactors ⊆ C := by
    intro p hp
    have dp := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd
    apply smooth p (Nat.prime_of_mem_primeFactors hp)
    rw [← hn]
    exact_mod_cast dp
  refine ⟨c, v, ?_, hn.symm.trans (by exact_mod_cast eq)⟩
  calc
    c = ∏ p ∈ c.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hc).symm
    _ ∣ ∏ p ∈ C, p := Finset.prod_dvd_prod_of_subset _ _ _ sub

lemma violetProduct (P : ℕ → Prop) (one : P 1)
    (mul : ∀ a b, P a → P b → P (a*b)) {n : ℕ} (pos : 0 < n)
    (good : ∀ p : ℕ, p.Prime → p ∣ n → P p) : P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 1
    · rw [hn]
      exact one
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    have hq : P (n / p) :=
      ih (n / p) (Nat.div_lt_self pos hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd pos hd) hp.pos)
        (fun q hpri hdq => good q hpri (hdq.trans (Nat.div_dvd_of_dvd hd)))
    rw [← Nat.div_mul_cancel hd]
    exact mul _ _ hq (good p hp hd)

lemma violetMem {T : Finset ℕ} {a p : ℕ} (da : a ∣ ∏ t ∈ T, t)
    (pri : ∀ t ∈ T, t.Prime) (hp : p.Prime) (d : p ∣ a) : p ∈ T := by
  obtain ⟨t, ht, hpt⟩ :=
    (hp.prime.dvd_finsetProd_iff (S := T) (fun t => t)).mp (d.trans da)
  rw [(Nat.prime_dvd_prime_iff_eq hp (pri t ht)).mp hpt]
  exact ht

lemma violetMod8 {a : ℕ} (x h : ZMod 8) (hx : x=2 ∨ x=6)
    (eq : x+(x-1)=(a : ZMod 8)*h^2) : (a : ZMod 8)=3 := by
  have test : ∀ b t : ZMod 8, 3 = b*t^2 → b = 3 := by decide
  have hx3 : x+(x-1) = 3 := by
    rcases hx with rfl | rfl <;> decide
  exact test (a : ZMod 8) h (hx3.symm.trans eq)

set_option maxRecDepth 2048 in
lemma violetAob (p : ℕ) (pm : p ∈ ({5,7,11,13,17,31,41,73,83} : Finset ℕ))
    (x l : ZMod p) (e : x+1=(4223123 : ZMod p)*l^2) (f : x+(x-1)=0) :
    p=13 ∨ p=31 := by
  have hit : 2 * ((4223123 : ZMod p) * l^2) = 3 := by
    rw [← e]
    calc
      _ = (x + (x-1)) + 3 := by ring
      _ = 3 := by rw [f, zero_add]
  have cases' : p=13 ∨ p=31 ∨
      ∀ t : ZMod p, 2 * ((4223123 : ZMod p) * t^2) ≠ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases cases' with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (h l hit)

lemma violetA {a : ℕ}
    (da : a ∣ (∏ p ∈ ({5,7,11,13,17,31,41,73,83} : Finset ℕ), p))
    (ok : ∀ p : ℕ, p.Prime → p ∣ a → p=13 ∨ p=31)
    (ha : (a : ZMod 8)=3) : a=403 := by
  have fact : (∏ p ∈ ({5,7,11,13,17,31,41,73,83} : Finset ℕ), p) =
      (5*7*11*17*41*73*83)*(13*31) := by
    simp [Finset.prod_insert]
  rw [fact] at da
  have cop : Nat.Coprime a (5*7*11*17*41*73*83) := by
    apply Nat.coprime_of_dvd
    intro p hp dp
    rcases ok p hp dp with rfl | rfl <;> decide
  have core : a ∣ 13*31 := cop.dvd_of_dvd_mul_left da
  have p13 : Nat.Prime 13 := by decide
  have p31 : Nat.Prime 31 := by decide
  have d13 : 13 ∣ a := by
    by_contra miss
    have d : a ∣ 31 :=
      (p13.coprime_iff_not_dvd.mpr miss).symm.dvd_of_dvd_mul_left core
    rcases (Nat.dvd_prime p31).mp d with e | e
    · rw [e] at ha
      exact (by decide : ((1 : ℕ) : ZMod 8) ≠ 3) ha
    · rw [e] at ha
      exact (by decide : ((31 : ℕ) : ZMod 8) ≠ 3) ha
  have d31 : 31 ∣ a := by
    by_contra miss
    have d : a ∣ 13 :=
      (p31.coprime_iff_not_dvd.mpr miss).symm.dvd_of_dvd_mul_right core
    rcases (Nat.dvd_prime p13).mp d with e | e
    · rw [e] at ha
      exact (by decide : ((1 : ℕ) : ZMod 8) ≠ 3) ha
    · rw [e] at ha
      exact (by decide : ((13 : ℕ) : ZMod 8) ≠ 3) ha
  have both : Nat.Coprime 13 31 := by decide
  exact Nat.dvd_antisymm core (both.mul_dvd_of_dvd_of_dvd d13 d31)

lemma violetChi11 (b k : ZMod 11) (eq : b*k^2= -1) : b^5= -1 := by
  have hk : k ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at eq
    exact (by decide : (0 : ZMod 11) ≠ -1) eq
  have fermat : ∀ t : ZMod 11, t ≠ 0 → t^10 = 1 := by decide
  calc
    b^5 = (b*k^2)^5 := by
      rw [mul_pow, ← pow_mul, show 2*5 = (10 : ℕ) by decide, fermat k hk, mul_one]
    _ = (-1 : ZMod 11)^5 := by rw [eq]
    _ = -1 := by decide

lemma violetChi37 (b k : ZMod 37) (eq : b*k^2=3) : b^18=1 := by
  have hk : k ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at eq
    exact (by decide : (0 : ZMod 37) ≠ 3) eq
  have fermat : ∀ t : ZMod 37, t ≠ 0 → t^36 = 1 := by decide
  calc
    b^18 = (b*k^2)^18 := by
      rw [mul_pow, ← pow_mul, show 2*18 = (36 : ℕ) by decide, fermat k hk, mul_one]
    _ = (3 : ZMod 37)^18 := by rw [eq]
    _ = 1 := by decide

lemma violetQ23 (x h : ZMod 23) (f : x+(x-1)=403*h^2)
    (side : (x-1)*(x+(x+1))^2=0) : x+(x+1)=3 := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  rcases mul_eq_zero.mp side with hx | hq
  · rw [sub_eq_zero.mp hx]; decide
  · have no : ∀ t : ZMod 23, (-2 : ZMod 23) ≠ 403*t^2 := by decide
    exfalso
    apply no h
    calc
      _ = x+(x-1) - (x+(x+1)) := by ring
      _ = _ := by rw [sq_eq_zero_iff.mp hq, sub_zero, f]

lemma violetQ37 (x h : ZMod 37) (f : x+(x-1)=403*h^2)
    (side : (x-1)*(x+(x+1))^2=0) : x+(x+1)=3 := by
  let _ : Fact (Nat.Prime 37) := ⟨by decide⟩
  rcases mul_eq_zero.mp side with hx | hq
  · rw [sub_eq_zero.mp hx]; decide
  · have no : ∀ t : ZMod 37, (-2 : ZMod 37) ≠ 403*t^2 := by decide
    exfalso
    apply no h
    calc
      _ = x+(x-1) - (x+(x+1)) := by ring
      _ = _ := by rw [sq_eq_zero_iff.mp hq, sub_zero, f]

lemma violetB {b : ℕ}
    (db : b ∣ ∏ p ∈ ({3,19,23,29,37,43,47,53,61,67,71,79} : Finset ℕ), p)
    (no23 : ¬ 23 ∣ b) (no37 : ¬ 37 ∣ b)
    (u : (b : ZMod 11)^5 = -1) (v : (b : ZMod 37)^18 = 1) : False := by
  have pos : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hb
    exact no23 (by rw [hb]; exact dvd_zero _)
  have h : ((b : ZMod 11)^5 = 1 ∧ (b : ZMod 37)^18 = 1) ∨
      ((b : ZMod 11)^5 = -1 ∧ (b : ZMod 37)^18 = -1) := by
    refine violetProduct (fun t =>
      ((t : ZMod 11)^5 = 1 ∧ (t : ZMod 37)^18 = 1) ∨
      ((t : ZMod 11)^5 = -1 ∧ (t : ZMod 37)^18 = -1)) ?_ ?_ pos ?_
    · decide
    · intro a c ha hc
      simp only [Nat.cast_mul, mul_pow]
      rcases ha with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases hc with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;>
        simp [ha, ha', hc, hc']
    · intro p hp hd
      have mem := violetMem db (by decide) hp hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact (no23 hd).elim
      · decide
      · exact (no37 hd).elim
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · rw [u] at h
    exact (by decide : (-1 : ZMod 11) ≠ 1) h
  · rw [v] at h
    exact (by decide : (1 : ZMod 37) ≠ -1) h

lemma violetZero {p a : ℕ} (d : p ∣ a) : (a : ZMod p)=0 := by
  obtain ⟨k,rfl⟩ := d
  rw [Nat.cast_mul,ZMod.natCast_self,zero_mul]

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  let pair {K : Type} [CommRing K] (u : K) : ℕ → K × K :=
    Nat.rec (motive := fun _ => K × K) (1,0) (fun _ z => (z.1*u+(u^2-1)*z.2,z.1+u*z.2))
  have pairZ {K : Type} [CommRing K] (u : K) : pair u 0 = (1,0) := rfl
  have pairS {K : Type} [CommRing K] (u : K) (i : ℕ) :
      pair u (i+1) = ((pair u i).1*u+(u^2-1)*(pair u i).2,(pair u i).1+u*(pair u i).2) := rfl
  let slope {K : Type} [Field K] [DecidableEq K] (x d : K) : Option K :=
    if d=0 then none else some (x/d)
  let turn {K : Type} [Field K] [DecidableEq K] (u : K) (z : Option K) : Option K :=
    z.elim (some u) (fun x => if x+u=0 then none else some (u-1/(x+u)))
  let rev {K : Type} [Neg K] (z : Option K) : Option K := z.map (fun x => -x)
  have slopeE {K : Type} [Field K] [DecidableEq K] (x d : K) :
      slope x d = if d=0 then none else some (x/d) := rfl
  have turnN {K : Type} [Field K] [DecidableEq K] (u : K) :
      turn u none = some u := rfl
  have turnS {K : Type} [Field K] [DecidableEq K] (u x : K) :
      turn u (some x) = if x+u=0 then none else some (u-1/(x+u)) := rfl
  have revS {K : Type} [Neg K] (x : K) : rev (some x)=some (-x) := rfl
  have revN {K : Type} [Neg K] : rev (none : Option K)=none := rfl

  have mirror {K : Type} [Field K] [DecidableEq K] (u : K) (z : Option K) :
      turn u (rev (turn u z)) = rev z := by
    cases z with
    | none => simp [turnS,turnN,revS,revN]
    | some t =>
      by_cases h : t+u=0
      · have eq : u = -t := eq_neg_of_add_eq_zero_right h
        simp only [turnS,turnN,revS,revN,if_pos h]
        exact congrArg some eq
      · rw [turnS, if_neg h, revS, turnS, revS]
        have hv : -(u-1/(t+u))+u=1/(t+u) := by ring
        rw [hv, if_neg (one_div_ne_zero h), one_div_one_div]
        congr 1
        ring

  have pairNorm {K : Type} [CommRing K] (u : K) (j : ℕ) :
      (pair u j).1^2 - (u^2-1)*(pair u j).2^2 = 1 := by
    induction j with
    | zero => simp [pairZ]
    | succ j ih =>
      simp only [pairS]
      calc
        _ = (pair u j).1^2 - (u^2-1)*(pair u j).2^2 := by ring
        _ = 1 := ih

  have pairCast {K : Type} [CommRing K] (u : ℤ) (j : ℕ) :
      ((pair u j).1 : K) = (pair (u : K) j).1 ∧
      ((pair u j).2 : K) = (pair (u : K) j).2 := by
    induction j with
    | zero => simp [pairZ]
    | succ j ih => simp [pairS, ih.1, ih.2]

  have slopeTurn {K : Type} [Field K] [DecidableEq K] (u x d : K)
      (hn : x^2 - (u^2-1)*d^2 = 1) :
      slope (x*u + (u^2-1)*d) (x + u*d) = turn u (slope x d) := by
    by_cases hd : d = 0
    · subst d
      have hx : x ≠ 0 := by
        intro hz
        simp [hz] at hn
      rw [mul_zero, add_zero, mul_zero, add_zero, slopeE, if_neg hx,
        slopeE, if_pos rfl, turnN]
      apply congrArg some
      rw [div_eq_iff hx, mul_comm]
    · have hsum : x/d + u = (x + u*d)/d := by
        rw [add_div, mul_div_cancel_right₀ _ hd]
      rw [slopeE, slopeE, if_neg hd, turnS, hsum]
      by_cases hz : x + u*d = 0
      · simp [hz]
      · have hq : (x + u*d)/d ≠ 0 := div_ne_zero hz hd
        rw [if_neg hz, if_neg hq]
        apply congrArg some
        rw [div_div_eq_mul_div, one_mul, div_eq_iff hz, sub_mul u _ _, div_mul_cancel₀ _ hz]
        ring

  have pairOrbit {K : Type} [Field K] [DecidableEq K] (u : K) (j : ℕ) :
      slope (pair u j).1 (pair u j).2 = (turn u)^[j] none := by
    induction j with
    | zero => simp [pairZ, slopeE]
    | succ j ih =>
      rw [pairS, Function.iterate_succ_apply', ← ih]
      exact slopeTurn u _ _ (pairNorm u j)

  have bigRoot (u s : ℤ) (j : ℕ) (hu : 240 ≤ u) (hs : s=1 ∨ s= -1) (hj : 0<j) :
      1 < (pair u j).1 + (u+s)*(pair u j).2 := by
    have hu0 : 0 ≤ u := by omega
    have hu1 : 1 ≤ u := by omega
    have hsq : 0 ≤ u^2 - 1 := by
      have h := mul_le_mul_of_nonneg_right hu1 hu0
      rw [one_mul] at h
      rw [pow_two]
      omega
    have bounds (i : ℕ) :
        1 ≤ (pair u i).1 ∧ 0 ≤ (pair u i).2 ∧ (0 < i → u ≤ (pair u i).1) := by
      induction i with
      | zero => simp [pairZ]
      | succ i ih =>
        have h := mul_le_mul_of_nonneg_right ih.1 hu0
        rw [one_mul] at h
        have hx := h.trans (le_add_of_nonneg_right (mul_nonneg hsq ih.2.1))
        have hy := add_nonneg (zero_le_one.trans ih.1) (mul_nonneg hu0 ih.2.1)
        simp only [pairS]
        exact ⟨hu1.trans hx, hy, fun _ => hx⟩
    have h := bounds j
    have hx : 1 < (pair u j).1 := (show 1 < u by omega).trans_le (h.2.2 hj)
    have hy := mul_nonneg (show 0 ≤ u+s by omega) h.2.1
    exact hx.trans_le (le_add_of_nonneg_right hy)

  have sameSign {K : Type} [CommRing K] (u : K) (j : ℕ) (hu : u^2=1) :
      (pair u j).1 + (u+u)*(pair u j).2 = (2*(j : K)+1)*u^j := by
    have aux : (pair u j).1 = u^j ∧ u * (pair u j).2 = (j : K) * u^j := by
      induction j with
      | zero => simp [pairZ]
      | succ i ih =>
        constructor
        · change (pair u i).1 * u + (u^2 - 1) * (pair u i).2 = u^(i+1)
          rw [hu, sub_self, zero_mul, add_zero, ih.1, pow_succ]
        · change u * ((pair u i).1 + u * (pair u i).2) = ((i+1 : ℕ) : K) * u^(i+1)
          rw [ih.1, ih.2, Nat.cast_add, Nat.cast_one, pow_succ]
          ring
    rw [aux.1, add_mul, aux.2]
    ring

  have midpoint {K : Type} [Field K] [DecidableEq K] (u s x d : K)
      (hs : s^2 = 1) (hn : x^2-(u^2-1)*d^2=1) (hz : x+(u+s)*d=0) :
      turn u (slope x d) = rev (slope x d) := by
    have hd : d ≠ 0 := by
      intro he
      rw [he, mul_zero, add_zero] at hz
      simp [he, hz] at hn
    have val : x/d=-(u+s) := by
      rw [div_eq_iff hd, neg_mul]
      exact eq_neg_of_add_eq_zero_left hz
    have sn : -s ≠ 0 := neg_ne_zero.mpr (by intro h; simp [h] at hs)
    have inv : 1/(-s) = -s := by
      rw [div_eq_iff sn, neg_mul_neg, ← pow_two, hs]
    rw [slopeE, if_neg hd, val, turnS, revS, show -(u+s)+u = -s by ring, if_neg sn, inv]
    congr 1
    ring

  have orbitPrime {K : Type} [Field K] [DecidableEq K] [Fintype K]
      (u s : K) (j : ℕ) (hs : s^2=1) (pr : (2*j+1).Prime)
      (zero : (pair u j).1 + (u+s)*(pair u j).2=0) :
      2*j+1 ≤ Fintype.card K + 1 := by
    have mid := midpoint u s _ _ hs (pairNorm u j) zero
    rw [pairOrbit] at mid
    have cycle := reflectOrbit (turn u) rev none j rfl (mirror u) mid
    have bound := orbitBound (turn u) none _ pr cycle (by simp [turnN])
    simpa only [Fintype.card_option] using bound

  have rootIndex (p : ℕ) (u s : ℤ) (j : ℕ)
      (hp : p.Prime) (hs : s=1 ∨ s= -1) (pr : (2*j+1).Prime)
      (dvd : (p : ℤ) ∣ (pair u j).1 + (u+s)*(pair u j).2) :
      2*j+1 ≤ p+1 := by
    let _ : Fact p.Prime := ⟨hp⟩
    have zero := reduceZero p _ dvd
    obtain ⟨hx,hd⟩ := pairCast (K:=ZMod p) u j
    rw [Int.cast_add, Int.cast_mul, Int.cast_add, hx, hd] at zero
    have sq : (s : ZMod p)^2=1 := by rcases hs with rfl|rfl <;> simp
    have h := orbitPrime _ _ _ sq pr zero
    rwa [ZMod.card] at h

  have repeatedPrime (p : ℕ) (u s : ℤ) (j : ℕ)
      (hp : p.Prime) (hs : s=1 ∨ s= -1) (hit : (p : ℤ) ∣ u+s)
      (dvd : (p : ℤ) ∣ (pair u j).1 + (u-s)*(pair u j).2) :
      p ∣ 2*j+1 := by
    let _ : Fact p.Prime := ⟨hp⟩
    have zero := reduceZero p _ dvd
    have opp := reduceZero p _ hit
    rw [Int.cast_add] at opp
    have minus : -(s : ZMod p) = (u : ZMod p) := (eq_neg_of_add_eq_zero_left opp).symm
    have sq : (u : ZMod p)^2=1 := by
      rw [← minus]
      rcases hs with rfl|rfl <;> simp
    obtain ⟨hx,hd⟩ := pairCast (K:=ZMod p) u j
    rw [Int.cast_add, Int.cast_mul, Int.cast_sub, hx, hd, sub_eq_add_neg, minus, sameSign _ _ sq] at zero
    have un : (u : ZMod p) ≠ 0 := by
      intro he
      simp [he] at sq
    have h := (mul_eq_zero.mp zero).resolve_right (pow_ne_zero _ un)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact h

  have cut (u s : ℤ) (j : ℕ) (C Y : Finset ℕ)
      (hu : 240 ≤ u) (hs : s=1 ∨ s= -1) (pr : (2*j+1).Prime)
      (cp : ∀ p ∈ C, p ≤ 239)
      (cm : C = ((u-s)*((pair u j).1 + (u+s)*(pair u j).2)^2).natAbs.primeFactors)
      (plus : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u+s)*((pair u j).1 + (u-s)*(pair u j).2)^2 →
        p ∈ Y ∨ (241≤p ∧ (p : ℤ) ∣ u+s)) :
      2*j+1 ≤ 239 ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (pair u j).1 + (u-s)*(pair u j).2 → q ∈ Y := by
    let A := (pair u j).1 + (u+s)*(pair u j).2
    have pos : 1 < A := bigRoot u s j hu hs (by have := pr.two_le; omega)
    have nn : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg (by omega)
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show A.natAbs ≠ 1 by omega)
    have hdiv : (p : ℤ) ∣ A := by
      rw [← nn]
      exact_mod_cast hpa
    have hpm : p ∈ C := by
      rw [cm]
      change p ∈ ((u-s)*A^2).natAbs.primeFactors
      apply Nat.mem_primeFactors.mpr
      rw [Int.natAbs_mul, Int.natAbs_pow]
      have un : u-s ≠ 0 := by omega
      exact ⟨hp,dvd_mul_of_dvd_right (dvd_pow hpa (by decide : 2 ≠ 0)) _,
        mul_ne_zero (Int.natAbs_ne_zero.mpr un) (pow_ne_zero _ (by omega))⟩
    have le : 2*j+1 ≤ 239 := by
      have := cp p hpm
      have := rootIndex p u s j hp hs pr hdiv
      omega
    refine ⟨le, ?_⟩
    intro q hq hdivQ
    rcases plus q hq (dvd_mul_of_dvd_right (dvd_pow hdivQ (by decide : 2 ≠ 0)) _) with h|h
    · exact h
    · have := Nat.le_of_dvd pr.pos (repeatedPrime q u s j hq hs h.2 hdivQ)
      omega

  have generalTurn {K : Type} [Field K] [DecidableEq K] (u x d : K)
      (hn : d = 0 → x ≠ 0) :
      slope (x*u + (u^2-1)*d) (x + u*d) = turn u (slope x d) := by
    by_cases hd : d = 0
    · have hx := hn hd
      subst d
      rw [mul_zero, add_zero, mul_zero, add_zero, slopeE, if_neg hx,
        slopeE, if_pos rfl, turnN]
      apply congrArg some
      rw [div_eq_iff hx, mul_comm]
    · have hsum : x/d + u = (x + u*d)/d := by
        rw [add_div, mul_div_cancel_right₀ _ hd]
      rw [slopeE, slopeE, if_neg hd, turnS, hsum]
      by_cases hz : x + u*d = 0
      · simp [hz]
      · have hq : (x + u*d)/d ≠ 0 := div_ne_zero hz hd
        rw [if_neg hz, if_neg hq]
        apply congrArg some
        rw [div_div_eq_mul_div, one_mul, div_eq_iff hz, sub_mul u _ _, div_mul_cancel₀ _ hz]
        ring

  have finiteOrbit {K : Type} [Field K] [DecidableEq K]
      (u w : K) (i : ℕ) :
      slope (w*(pair u i).1 + (u^2-1)*(pair u i).2)
        (w*(pair u i).2 + (pair u i).1) =
        (turn u)^[i] (some w) := by
    induction i with
    | zero => simp [pairZ, slopeE]
    | succ i ih =>
      let x := (pair u i).1
      let d := (pair u i).2
      have nz : w*d+x = 0 → w*x+(u^2-1)*d ≠ 0 := by
        intro hd hx
        have h : (w*d+x)*x - (w*x+(u^2-1)*d)*d = 1 := by
          calc
            _ = x^2-(u^2-1)*d^2 := by ring
            _ = 1 := pairNorm u i
        simp [hd, hx] at h
      rw [Function.iterate_succ_apply', ← ih, ← generalTurn u _ _ nz]
      simp only [pairS]
      dsimp only [x,d]
      congr 1 <;> ring

  have allOrbit {K : Type} [Field K] [DecidableEq K] (u s : K) (j : ℕ)
      (hs : s^2=1) (zero : (pair u j).1 + (u+s)*(pair u j).2=0) :
      ∀ z, (turn u)^[2*j+1] z=z := by
    have mid := midpoint u s _ _ hs (pairNorm u j) zero
    rw [pairOrbit] at mid
    have cyc := reflectOrbit (turn u) rev none j rfl (mirror u) mid
    intro z
    cases z with
    | none => exact cyc
    | some w =>
      have hd : (pair u (2*j+1)).2=0 := by
        by_contra hn
        rw [← pairOrbit, slopeE, if_neg hn] at cyc
        contradiction
      have hx : (pair u (2*j+1)).1≠0 := by
        intro h
        have e := pairNorm u (2*j+1)
        simp [hd,h] at e
      rw [← finiteOrbit, slopeE]
      simp [hd,hx]

  have pointFixed {K : Type} [Field K] [DecidableEq K] (u : K) (z : Option K)
      (fix : turn u z = z) : ∃ t : K, z = some t ∧ t^2 = u^2-1 := by
    cases z with
    | none => simp [turnN] at fix
    | some t =>
      refine ⟨t, rfl, ?_⟩
      by_cases hz : t+u = 0
      · simp [turnS, hz] at fix
      rw [turnS, if_neg hz] at fix
      have ht : u - 1/(t+u) = t := Option.some.inj fix
      have h : (u-t)*(t+u) = 1 := by
        calc
          _ = (u-(u-1/(t+u)))*(t+u) := by rw [ht]
          _ = 1 := by rw [sub_sub_cancel, div_mul_cancel₀ _ hz]
      calc
        t^2 = u^2 - (u-t)*(t+u) := by ring
        _ = u^2-1 := by rw [h]

  have pointOfRoot {K : Type} [Field K] [DecidableEq K] (u t : K)
      (ht : t^2 = u^2-1) : turn u (some t) = some t := by
    have h : (u-t)*(t+u) = 1 := by
      calc
        _ = u^2 - t^2 := by ring
        _ = 1 := by rw [ht, sub_sub_cancel]
    have hz : t+u ≠ 0 := by
      intro he
      simp [he] at h
    have hv : 1/(t+u) = u-t := (div_eq_iff hz).mpr h.symm
    rw [turnS, if_neg hz, hv, sub_sub_cancel]

  have fixedSetCard {K : Type} [Field K] [DecidableEq K] (u : K)
      (S : Finset (Option K)) (hf : ∀ z ∈ S, turn u z = z) : S.card ≤ 2 := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    obtain ⟨t, _, ht⟩ := pointFixed u z (hf z hz)
    have sub : S ⊆ ({some t, some (-t)} : Finset (Option K)) := by
      intro a ha
      obtain ⟨x, rfl, hx⟩ := pointFixed u a (hf a ha)
      have hp : (x-t)*(x+t) = 0 := by
        calc
          _ = x^2-t^2 := by ring
          _ = 0 := by rw [hx, ht, sub_self]
      rcases mul_eq_zero.mp hp with he | he
      · rw [sub_eq_zero.mp he]
        simp
      · rw [eq_neg_of_add_eq_zero_left he]
        simp
    apply (Finset.card_le_card sub).trans
    simpa using Finset.card_insert_le (some t) ({some (-t)} : Finset (Option K))

  have fixedCount {K : Type} [Field K] [DecidableEq K] [Fintype K] (u : K) :
      (Finset.univ.filter (fun z : Option K => turn u z = z)).card ≤ 2 := by
    apply fixedSetCard u
    intro z hz
    exact (Finset.mem_filter.mp hz).2

  have oneFixed {K : Type} [Field K] [DecidableEq K] [Fintype K]
      (two : (2 : K) ≠ 0) (u s : K) (j : ℕ)
      (hs : s^2=1) (zero : (pair u j).1 + (u+s)*(pair u j).2=0)
      (one : (Finset.univ.filter (fun z : Option K => turn u z = z)).card = 1) :
      u = s := by
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp one
    have fix : ∀ a : Option K, turn u a = a ↔ a=z := by
      intro a
      have := Finset.ext_iff.mp hz a
      simpa using this
    obtain ⟨t,he,ht⟩ := pointFixed u z ((fix z).mpr rfl)
    have he' : some (-t) = z := (fix _).mp (pointOfRoot u (-t) (by rwa [neg_sq]))
    have hn := Option.some.inj (he'.trans he)
    have tz : t=0 := by
      apply (mul_eq_zero.mp (show 2*t=0 by rw [two_mul, ← neg_eq_iff_add_eq_zero, hn])).resolve_left two
    have sq : u^2=1 := by rw [tz, zero_pow (by decide)] at ht; exact sub_eq_zero.mp ht.symm
    have zz : (u-s)*(u+s)=0 := by
      calc
        _ = u^2-s^2 := by ring
        _ = 0 := by rw [sq,hs,sub_self]
    rcases mul_eq_zero.mp zz with eq|no
    · exact sub_eq_zero.mp eq
    · have h := pairNorm u j
      rw [no,zero_mul,add_zero] at zero
      simp [sq,zero] at h

  have divisorCases (u s : ℤ) (j p : ℕ) (hp : p.Prime) (large : 2<p)
      (hs : s=1 ∨ s= -1) (pr : (2*j+1).Prime)
      (dvd : (p : ℤ) ∣ (pair u j).1 + (u+s)*(pair u j).2) :
      (2*j+1 ∣ p-1) ∨ (2*j+1 ∣ p+1) ∨ (2*j+1=p ∧ (p : ℤ) ∣ u-s) := by
    let _ : Fact p.Prime := ⟨hp⟩
    have zero := reduceZero p _ dvd
    obtain ⟨hx,hd⟩ := pairCast (K:=ZMod p) u j
    rw [Int.cast_add, Int.cast_mul, Int.cast_add, hx, hd] at zero
    have sq : (s : ZMod p)^2=1 := by rcases hs with rfl|rfl <;> simp
    have h := card_mod _ _ pr (allOrbit _ _ _ sq zero)
    rw [Fintype.card_option,ZMod.card] at h
    have num := fixedCount (u : ZMod p)
    generalize he : (Finset.univ.filter (fun z : Option (ZMod p) => turn (u : ZMod p) z = z)).card = f at h num
    have ff : f=0 ∨ f=1 ∨ f=2 := by omega
    rcases ff with rfl|rfl|rfl
    · exact Or.inr (Or.inl h)
    · right; right
      rw [Nat.add_sub_cancel] at h
      have two : (2 : ZMod p) ≠ 0 := by
        have nd : ¬ p ∣ 2 := fun hd => (not_le_of_gt large) (Nat.le_of_dvd (by decide) hd)
        simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
      have eq := oneFixed two _ _ j sq zero he
      refine ⟨(Nat.prime_dvd_prime_iff_eq pr hp).mp h,?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,eq,sub_self]
    · left
      rwa [show p+1-2=p-1 by omega] at h

  have tulipPairExpansion (u s : ℤ) (j : ℕ) (hs : s^2 = 1) :
      (u-s)^2 ∣ 3*s^j*((pair u j).1 + (u+s)*(pair u j).2) -
        (2*(j : ℤ)+1)*(3 + (j : ℤ)*((j : ℤ)+1)*(s*u-1)) := by
    let A (i : ℕ) := (pair u i).1 + (u+s)*(pair u i).2
    let b (i : ℕ) := s^i*A i
    have recA (i : ℕ) : A (i+2) = 2*u*A (i+1) - A i := by
      simp only [A, pairS]
      ring
    have zero : b 0 = 1 := by simp [b, A, pairZ]
    have one : b 1 = 2*(s*u-1)+3 := by
      calc
        _ = 2*s*u+s^2 := by simp [b, A, pairZ,pairS]; ring
        _ = _ := by rw [hs]; ring
    have step (i : ℕ) : b (i+2) = 2*(s*u-1+1)*b (i+1) - b i := by
      calc
        _ = 2*(s*u)*b (i+1) - s^2*b i := by
          simp only [b, recA i, pow_add, pow_one]
          ring
        _ = _ := by rw [hs]; ring
    have ht : s*u-1 = s*(u-s) := by rw [mul_sub, ← pow_two, hs]
    have hsq : (s*u-1)^2 = (u-s)^2 := by rw [ht, mul_pow, hs, one_mul]
    have result := tulipExpansion b (s*u-1) zero one step j
    rw [hsq] at result
    rw [mul_assoc 3 (s^j)]
    exact result

  have tulipNoSquare {u s p : ℤ} (j : ℕ) (hs : s^2 = 1)
      (hp : p = 2*(j : ℤ)+1) (large : 5 ≤ p) (same : p ∣ u-s) :
      ¬ p^2 ∣ (pair u j).1 + (u+s)*(pair u j).2 := by
    have he := tulipPairExpansion u s j hs
    rw [← hp] at he
    obtain ⟨w, hw⟩ := he
    obtain ⟨v, hv⟩ := same
    rintro ⟨m, hm⟩
    have ht : s*u-1 = s*(u-s) := by rw [mul_sub, ← pow_two, hs]
    have dvd3 : p ∣ (3 : ℤ) := by
      refine ⟨3*s^j*m - (j : ℤ)*((j : ℤ)+1)*s*v - v^2*w, ?_⟩
      apply mul_left_cancel₀ (show p ≠ 0 by omega)
      calc
        p*3 = 3*s^j*((pair u j).1 + (u+s)*(pair u j).2) -
            p*((j : ℤ)*((j : ℤ)+1)*(s*u-1)) - (u-s)^2*w := by
          rw [← hw]
          ring
        _ = _ := by rw [hm, ht, hv]; ring
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) dvd3
    omega

  have tulipLarge (u s : ℤ) (j : ℕ) (hs : s^2 = 1) (hu : 4 ≤ u) (hj : 0<j) :
      2*(j : ℤ)+1 < (pair u j).1 + (u+s)*(pair u j).2 := by
    have hl : 0 ≤ u := by omega
    have hs' : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
    have hsq : 0 ≤ u^2-1 := by
      have h := mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) hl
      rw [one_mul] at h
      rw [pow_two]
      omega
    have bounds (i : ℕ) : 1+3*(i : ℤ) ≤ (pair u i).1 ∧ 0 ≤ (pair u i).2 := by
      induction i with
      | zero => simp [pairZ]
      | succ i ih =>
        have hx : 0 ≤ (pair u i).1 := by omega
        have hx' := mul_le_mul_of_nonneg_left hu hx
        have hd := mul_nonneg hsq ih.2
        have hy := mul_nonneg hl ih.2
        simp only [pairS, Nat.cast_succ]
        constructor <;> omega
    have hb := bounds j
    have hd := mul_nonneg (show 0 ≤ u+s by omega) hb.2
    omega

  have otherHit (u s : ℤ) (j : ℕ) (hu : 240 ≤ u) (hs : s=1 ∨ s= -1)
      (pr : (2*j+1).Prime) (big : 5 ≤ 2*j+1)
      (oddp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (pair u j).1 + (u+s)*(pair u j).2 → 2<p) :
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (pair u j).1 + (u+s)*(pair u j).2 ∧
        (2*j+1 ∣ p-1 ∨ 2*j+1 ∣ p+1) := by
    let A := (pair u j).1 + (u+s)*(pair u j).2
    have sq : s^2=1 := by rcases hs with rfl|rfl <;> decide
    have gr : ((2*j+1 : ℕ) : ℤ)<A := by
      push_cast
      exact tulipLarge u s j sq (by omega) (by omega)
    have nosq : ¬ ((2*j+1 : ℕ) : ℤ)^2 ∣ A := by
      intro hit
      have d : ((2*j+1 : ℕ) : ℤ) ∣ A := by
        rw [pow_two] at hit
        exact dvd_trans (dvd_mul_right _ _) hit
      rcases divisorCases u s j (2*j+1) pr (by omega) hs pr d with dl|dr|⟨_,same⟩
      · have := Nat.le_of_dvd (show 0<2*j+1-1 by omega) dl
        omega
      · have h : (2*j+1) ∣ 1 := (Nat.dvd_add_right (dvd_refl (2*j+1))).mp dr
        have := Nat.le_of_dvd (by decide : 0<1) h
        omega
      · exact tulipNoSquare j sq (by push_cast; rfl) (by omega) same hit
    obtain ⟨p,hp,dp,ne⟩ := otherDivisor gr (by omega) nosq
    refine ⟨p,hp,dp,?_⟩
    rcases divisorCases u s j p hp (oddp p hp dp) hs pr dp with h|h|e
    · exact Or.inl h
    · exact Or.inr h
    · exact (ne e.1.symm).elim

  have cut41 (u s : ℤ) (j : ℕ) (C Y : Finset ℕ)
      (hu : 240 ≤ u) (hs : s=1 ∨ s= -1) (pr : (2*j+1).Prime)
      (nine : C.card=9) (cp : ∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239)
      (lo : 2*(∏ p ∈ C, (p-1)) < (∏ p ∈ C,p))
      (twelve : Y.card=12) (sep : Disjoint C Y)
      (yp : ∀ q ∈ Y, q.Prime ∧ 2<q ∧ q≤239)
      (hi : 2*400000000000000*(∏ q ∈ Y, (q-1))*240 ≤
        400000000000001*(∏ q ∈ Y,q)*241)
      (cm : C = ((u-s)*((pair u j).1 + (u+s)*(pair u j).2)^2).natAbs.primeFactors)
      (plus : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u+s)*((pair u j).1 + (u-s)*(pair u j).2)^2 →
        p ∈ Y ∨ (241≤p ∧ (p : ℤ) ∣ u+s)) :
      2*j+1 ≤ 41 := by
    by_contra! h
    have high : 43≤2*j+1 := by omega
    let A := (pair u j).1 + (u+s)*(pair u j).2
    have abig : 1 < A := bigRoot u s j hu hs (by omega)
    have pos := mul_pos (show 0 < u-s by omega) (pow_pos (show 0 < A by omega) 2)
    have ac : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ A → p ∈ C := by
      intro p hp dp
      have d := dvd_mul_of_dvd_right (dvd_pow dp (by decide : 2 ≠ 0)) (u-s)
      have hn : ((u-s)*A^2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr pos.ne'
      have nat : p ∣ ((u-s)*A^2).natAbs := by
        have h : (p : ℤ) ∣ (((u-s)*A^2).natAbs : ℤ) := by
          rw [Int.natAbs_of_nonneg pos.le]
          exact d
        exact_mod_cast h
      rw [cm]
      exact Nat.mem_primeFactors.mpr ⟨hp,nat,hn⟩
    have yc := (cut u s j C Y hu hs pr (fun p hp => (cp p hp).2.2) cm plus).2
    rw [sub_eq_add_neg] at yc
    obtain ⟨p,pp,dp,gp⟩ := otherHit u s j hu hs pr (by omega) (by
      intro p hp d
      have := (cp p (ac p hp d)).2.1
      omega)
    obtain ⟨q,qp,dq,gq⟩ := otherHit u (-s) j hu (by omega) pr (by omega)
      (fun q hp d => (yp q (yc q hp d)).2.1)
    have pc := ac p pp dp
    have qy := yc q qp dq
    have ne : p ≠ q := by
      intro eq
      exact Finset.disjoint_left.mp sep pc (eq.symm ▸ qy)
    have card : (C ∪ Y).card=21 := by rw [Finset.card_union_of_disjoint sep,nine,twelve]
    have ok : ∀ r ∈ C ∪ Y, r.Prime ∧ 2<r := by
      intro r hr
      rcases Finset.mem_union.mp hr with hr|hr
      · have := cp r hr
        exact ⟨this.1,by omega⟩
      · exact ⟨(yp r hr).1,(yp r hr).2.1⟩
    have pu : p ∈ C ∪ Y := Finset.mem_union_left _ pc
    have qu : q ∈ C ∪ Y := Finset.mem_union_right _ qy
    have bad := forbiddenPair _ card ok (jointRatio C Y sep (fun q hq => (yp q hq).2.1) lo hi)
    rcases lt_or_gt_of_ne ne with lt|lt
    · have v := sortedLower high pr pp qp (ok p pu).2 lt gp gq
      exact bad p q pu qu ne v.1 v.2
    · have v := sortedLower high pr qp pp (ok q qu).2 lt gq gp
      exact bad q p qu pu ne.symm v.1 v.2

  have rec_eq_pair (u : ℤ) (j : ℕ) :
      Nat.rec (motive := fun _ => ℤ × ℤ) (1,0)
        (fun _ z => (z.1*u+(u^2-1)*z.2, z.1+u*z.2)) j = pair u j := rfl

  have kernels (C Y : Finset ℕ) (u s A Q : ℤ) (a b w v t g j : ℕ)
      (ha : A=(a : ℤ)*(v : ℤ)^2) (hb : Q=(b : ℤ)*(t : ℤ)^2)
      (eq : u-s=(g : ℤ)*(w : ℤ)^2)
      (pa : A=(pair u j).1 + (u+s)*(pair u j).2)
      (pb : Q=(pair u j).1 + (u-s)*(pair u j).2)
      (cm : C=((u-s)*A^2).natAbs.primeFactors)
      (pos : 0 < (u-s)*A^2)
      (ym : ∀ q ∈ Y, (q : ℤ) ∣ (u+s)*Q^2)
      (p : ℕ) :
      ∃ x l h k : ZMod p,
        let z := pair x j
        let F := z.1+(x+s)*z.2
        let G := z.1+(x-s)*z.2
        x-s=(g : ZMod p)*l^2 ∧ F=(a : ZMod p)*h^2 ∧ G=(b : ZMod p)*k^2 ∧
        (p∈C → (x-s)*F^2=0) ∧ (p∈Y → (x+s)*G^2=0) := by
    have cz : p ∈ C → ((u : ZMod p)-s)*(A : ZMod p)^2=0 := by
      intro hp
      rw [cm] at hp
      have d := Nat.dvd_of_mem_primeFactors hp
      have dz : (p : ℤ) ∣ (u-s)*A^2 := by
        rw [← Int.natAbs_of_nonneg pos.le]
        exact_mod_cast d
      simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow] using reduceZero p _ dz
    have yz : p ∈ Y → ((u : ZMod p)+s)*(Q : ZMod p)^2=0 := by
      intro hp
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow] using reduceZero p _ (ym p hp)
    obtain ⟨hx,hd⟩ := pairCast (K:=ZMod p) u j
    have a1 := congrArg (fun r : ℤ => (r : ZMod p)) pa
    have b1 := congrArg (fun r : ℤ => (r : ZMod p)) pb
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, hx, hd] at a1 b1
    refine ⟨u,w,v,t,?_⟩
    dsimp only
    rw [← a1, ← b1]
    refine ⟨?_,?_,?_,cz,yz⟩
    · simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_pow] using
        congrArg (fun r : ℤ => (r : ZMod p)) eq
    · rw [ha, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast]
    · rw [hb, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast]

  let bounded41 : Prop :=
    ∀ C : Finset ℕ, C.card=9 → (∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239) →
      let B := ∏ p ∈ C,p
      let V := ∏ p ∈ C,(p-1)
      2*V<B →
    ∀ Y : Finset ℕ, Y.card=12 → 3∈Y → Disjoint C Y →
      (∀ q ∈ Y, q.Prime ∧ 2<q ∧ q≤239) →
      2*400000000000000*(∏ q ∈ Y, (q-1))*240 ≤
        400000000000001*(∏ q ∈ Y,q)*241 →
      5 ∈ C → 7 ∈ C →
      ({3,5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ) ⊆ C ∪ Y →
    ∀ (g : ℕ) (s : ℤ), g ∣ B →
      ((s=1 ∧ g%4=1 ∧ (∀ q ∈ Y, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2+2*g) 0)) ∨
       (s= -1 ∧ g%4=3 ∧ (∀ q ∈ Y, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2) (2*g)))) →
    ∀ j a b : ℕ, (2*j+1).Prime → 2*j+1 ≤ 41 →
      a ∣ B → b ∣ ∏ p ∈ Y,p →
      (∃ x h k : ZMod 8,
        let z := pair x j
        (x=2 ∨ x=6) ∧ z.1+(x+s)*z.2=(a : ZMod 8)*h^2 ∧
          z.1+(x-s)*z.2=(b : ZMod 8)*k^2) →
      (∀ p ∈ C ∪ Y, ∃ x l h k : ZMod p,
        let z := pair x j
        let F := z.1+(x+s)*z.2
        let G := z.1+(x-s)*z.2
        x-s=(g : ZMod p)*l^2 ∧ F=(a : ZMod p)*h^2 ∧ G=(b : ZMod p)*k^2 ∧
        (p∈C → (x-s)*F^2=0) ∧ (p∈Y → (x+s)*G^2=0)) → False

  have finiteObstruction41 (test : bounded41) : OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
    intro C nine cp B V ratio Y twelve three dis yp projected g s gd filter u w j hu eq pr z A Q cm ym plus
    have hs : s=1 ∨ s= -1 := filter.imp (fun h => h.1) (fun h => h.1)
    have hj : 0 < j := by have := pr.two_le; omega
    have hz : z=pair u j := rec_eq_pair u j
    have pa : A=(pair u j).1 + (u+s)*(pair u j).2 := by unfold A; rw [hz]
    have pb : Q=(pair u j).1 + (u-s)*(pair u j).2 := by unfold Q; rw [hz]
    have abig : 1 < A := pa.symm ▸ bigRoot u s j hu hs hj
    have qbig : 1 < Q := by
      rw [pb, sub_eq_add_neg]
      exact bigRoot u (-s) j hu (by omega) hj
    have pos := mul_pos (show 0 < u-s by omega) (pow_pos (show 0 < A by omega) 2)
    have guard : 2*j+1 ≤ 239 ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ Q → p∈Y := by
      rw [pa] at cm
      rw [pb] at plus ⊢
      exact cut u s j C Y hu hs pr (fun p hp => (cp p hp).2.2) cm plus
    have ac : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ A → p ∈ C := by
      intro p hp dp
      have d := dvd_mul_of_dvd_right (dvd_pow dp (by decide : 2 ≠ 0)) (u-s)
      have hn : ((u-s)*A^2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr pos.ne'
      have nat : p ∣ ((u-s)*A^2).natAbs := by
        have h : (p : ℤ) ∣ (((u-s)*A^2).natAbs : ℤ) := by
          rw [Int.natAbs_of_nonneg pos.le]
          exact d
        exact_mod_cast h
      rw [cm]
      exact Nat.mem_primeFactors.mpr ⟨hp,nat,hn⟩
    obtain ⟨a,v,da,ha⟩ := kernelWitness abig ac
    obtain ⟨b,t,db,hb⟩ := kernelWitness qbig guard.2
    have narrow : 2*j+1 ≤ 41 := by
      rw [pa] at cm
      rw [pb] at plus
      exact cut41 u s j C Y hu hs pr nine cp ratio twelve dis yp projected cm plus
    have sm := tulip57 C nine (fun p hp => ⟨(cp p hp).1,(cp p hp).2.1⟩) ratio
    have card : (C ∪ Y).card=21 := by rw [Finset.card_union_of_disjoint dis,nine,twelve]
    have ok : ∀ r ∈ C ∪ Y, r.Prime ∧ 2<r := by
      intro r hr
      rcases Finset.mem_union.mp hr with hr|hr
      · have := cp r hr
        exact ⟨this.1,by omega⟩
      · exact ⟨(yp r hr).1,(yp r hr).2.1⟩
    have force := mandatory14 _ card ok
      (jointRatio C Y dis (fun q hq => (yp q hq).2.1) ratio projected)
    have hg : (4 : ℤ) ∣ (g : ℤ)-s := by
      rcases filter with ⟨h1,h2,_⟩|⟨h1,h2,_⟩ <;> omega
    have two : 2 ∉ C := fun h => by have := cp 2 h; omega
    have four := tulipMod4 hs hg eq two cm hu (by omega)
    have eight : (u : ZMod 8)=2 ∨ (u : ZMod 8)=6 := by
      rcases (show (8 : ℤ) ∣ u-2 ∨ (8 : ℤ) ∣ u-6 by omega) with d|d
      · left
        apply sub_eq_zero.mp
        simpa using reduceZero 8 (u-2) d
      · right
        apply sub_eq_zero.mp
        simpa using reduceZero 8 (u-6) d
    refine test C nine cp ratio Y twelve three dis yp projected sm.1 sm.2 force g s gd filter j a b
      pr narrow da db ?_ (fun p _ => kernels C Y u s A Q a b w v t g j ha hb eq pa pb cm pos ym p)

    obtain ⟨hx,hd⟩ := pairCast (K:=ZMod 8) u j
    have a1 := congrArg (fun r : ℤ => (r : ZMod 8)) pa
    have b1 := congrArg (fun r : ℤ => (r : ZMod 8)) pb
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, hx, hd] at a1 b1
    refine ⟨u,v,t,eight,?_,?_⟩
    · rw [← a1, ha, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast]
    · rw [← b1, hb, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast]

  have violetLast (a b : ℕ) :
      let C : Finset ℕ := {5,7,11,13,17,31,41,73,83}
      let Y : Finset ℕ := {3,19,23,29,37,43,47,53,61,67,71,79}
      let s : ℤ := -1
      let j : ℕ := 1
      let g : ℕ := 4223123
      a ∣ (∏ p ∈ C,p) → b ∣ (∏ p ∈ Y,p) →
      (∃ x h k : ZMod 8,
        let z := pair x j
        (x=2 ∨ x=6) ∧ z.1+(x+s)*z.2=(a : ZMod 8)*h^2 ∧
          z.1+(x-s)*z.2=(b : ZMod 8)*k^2) →
      (∀ p ∈ C ∪ Y, ∃ x l h k : ZMod p,
        let z := pair x j
        let F := z.1+(x+s)*z.2
        let G := z.1+(x-s)*z.2
        x-s=(g : ZMod p)*l^2 ∧ F=(a : ZMod p)*h^2 ∧ G=(b : ZMod p)*k^2 ∧
        (p∈C → (x-s)*F^2=0) ∧ (p∈Y → (x+s)*G^2=0)) → False := by
    intro C Y s j g da db eight every
    have roots : ∀ p ∈ C ∪ Y, ∃ x l h k : ZMod p,
        x+1=4223123*l^2 ∧ x+(x-1)=(a : ZMod p)*h^2 ∧ x+(x+1)=(b : ZMod p)*k^2 ∧
        (p∈C → (x+1)*(x+(x-1))^2=0) ∧ (p∈Y → (x-1)*(x+(x+1))^2=0) := by
      intro p pm
      obtain ⟨x,l,h,k,e⟩ := every p pm
      refine ⟨x,l,h,k,?_⟩
      simpa [j,s,g,pairZ,pairS,sub_eq_add_neg] using e
    have a8 : (a : ZMod 8) = 3 := by
      obtain ⟨x,h,k,hx,he,_⟩ := eight
      exact violetMod8 x h hx (by simpa [j,s,pairZ,pairS,sub_eq_add_neg] using he)
    have only : ∀ p : ℕ, p.Prime → p ∣ a → p=13 ∨ p=31 := by
      intro p hp dp
      have pm := violetMem da (by decide) hp dp
      obtain ⟨x,l,h,k,e,f,_⟩ := roots p (Finset.mem_union_left _ pm)
      rw [violetZero dp,zero_mul] at f
      exact violetAob p pm x l e f
    have a403 := violetA da only a8
    subst a
    have e11 : (b : ZMod 11)^5 = -1 := by
      let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
      obtain ⟨x,l,h,k,e,_,q,left,_⟩ := roots 11 (by decide)
      have nz : x+(x-1) ≠ 0 := by
        intro hx
        have := violetAob 11 (by decide) x l e hx
        omega
      have hz := (mul_eq_zero.mp (left (by decide))).resolve_right (pow_ne_zero 2 nz)
      apply violetChi11 _ k
      rw [← q]
      calc
        _ = 2*(x+1)-1 := by ring
        _ = -1 := by rw [hz]; ring
    have e23 : ∃ k : ZMod 23, (b : ZMod 23)*k^2=3 := by
      obtain ⟨x,l,h,k,_,f,q,_,right⟩ := roots 23 (by decide)
      refine ⟨k,q.symm.trans (violetQ23 x h ?_ (right (by decide)))⟩
      simpa using f
    have e37 : ∃ k : ZMod 37, (b : ZMod 37)*k^2=3 := by
      obtain ⟨x,l,h,k,_,f,q,_,right⟩ := roots 37 (by decide)
      refine ⟨k,q.symm.trans (violetQ37 x h ?_ (right (by decide)))⟩
      simpa using f
    obtain ⟨k23,h23⟩ := e23
    obtain ⟨k37,h37⟩ := e37
    refine violetB db ?_ ?_ e11 (violetChi37 _ k37 h37)
    · intro d
      rw [violetZero d,zero_mul] at h23
      exact (by decide : (0 : ZMod 23) ≠ 3) h23
    · intro d
      rw [violetZero d,zero_mul] at h37
      exact (by decide : (0 : ZMod 37) ≠ 3) h37

  have violetRec {K : Type} [CommRing K] (x : K) (j : ℕ) :
      Nat.rec (motive := fun _ => K × K) (1,0)
        (fun _ z => (z.1*x+(x^2-1)*z.2, z.1+x*z.2)) j = pair x j := rfl

  have violetLift (first : H1) (rest : H2) : bounded41 := by
    intro C nine cp B V ratio Y twelve three dis yp projected five seven all g s gd filter
      j a b pr top da db eight every
    by_cases small : j=1
    · subst j
      have get := first C nine cp ratio Y twelve three dis yp projected five seven all
        g s gd filter a da
      have h8 : ∃ x h : ZMod 8, (x=2 ∨ x=6) ∧ x+(x+s)=(a : ZMod 8)*h^2 := by
        obtain ⟨x,h,k,hx,f,_⟩ := eight
        exact ⟨x,h,hx,by simpa [pairZ,pairS] using f⟩
      have row := get h8 (by
        intro p pm
        obtain ⟨x,l,h,k,e,f,_,c,y⟩ := every p pm
        exact ⟨x,l,h,e,by simpa [pairZ,pairS] using f,by simpa [pairZ,pairS] using c,by simpa [pairZ,pairS] using y⟩)
      obtain ⟨rfl,rfl,rfl,rfl⟩ := row
      exact violetLast a b da db eight every
    · have hj : 5 ≤ 2*j+1 := by have := pr.two_le; omega
      refine rest C nine cp ratio Y twelve three dis yp projected five seven all g s gd
        filter j a hj pr top da ?_ ?_
      · obtain ⟨x,h,k,hx,f,_⟩ := eight
        refine ⟨x,h,?_⟩
        dsimp only
        rw [violetRec]
        exact ⟨hx,f⟩
      · intro p pm
        obtain ⟨x,l,h,k,e,f,_,c,y⟩ := every p pm
        refine ⟨x,l,h,?_⟩
        dsimp only
        rw [violetRec]
        exact ⟨e,f,c,y⟩

  exact fun h k => finiteObstruction41 (violetLift h k)

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
