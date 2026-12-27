import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

lemma prefixHeight (B V : ℕ) (X : Finset ℕ) (hb : 0 < B)
    (hp : ∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
      let L := B*(∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      R < L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z ≤ t) ∧
        L < (L-R)*z ∧ (L-R)*z < (X.card+2-Y.card)*L) :
    ((X.card+2)*B)*(∏ t ∈ X, t) ≤ ((X.card+2)*B)^(2^X.card) := by
  let K := (X.card+2)*B
  have pos : 0 < K := Nat.mul_pos (by omega) hb
  have grow : ∀ i : ℕ, i ≤ X.card →
      ∃ Y : Finset ℕ, Y ⊆ X ∧ Y.card = i ∧ K*(∏ t ∈ Y, t) ≤ K^(2^i) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨Y, sub, cardY, bound⟩ := ih (by omega)
      let L := B*(∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      obtain ⟨gap, z, hz, _, _, upper⟩ := hp Y sub (by omega)
      change R < L at gap
      change (L-R)*z < (X.card+2-Y.card)*L at upper
      have pred : (∏ q ∈ Y, (q-1)) ≤ ∏ q ∈ Y, q :=
        Finset.prod_le_prod' fun q _ => Nat.sub_le q 1
      have small : z < K^(2^i) := calc
        z = 1*z := (one_mul z).symm
        _ ≤ (L-R)*z := Nat.mul_le_mul_right z (Nat.sub_pos_of_lt gap)
        _ < (X.card+2-Y.card)*L := upper
        _ ≤ (X.card+2)*(B*(∏ q ∈ Y, q)) :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_left B pred)
        _ = K*(∏ q ∈ Y, q) := (Nat.mul_assoc _ _ _).symm
        _ ≤ K^(2^i) := bound
      obtain ⟨zx, fresh⟩ := Finset.mem_sdiff.mp hz
      refine ⟨insert z Y, ?_, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | h
        · exact zx
        · exact sub h
      · rw [Finset.card_insert_of_notMem fresh, cardY]
      · rw [Finset.prod_insert fresh]
        calc
          K*(z*(∏ t ∈ Y, t)) = z*(K*(∏ t ∈ Y, t)) := by ac_rfl
          _ ≤ z*K^(2^i) := Nat.mul_le_mul_left z bound
          _ ≤ K^(2^i)*K^(2^i) :=
            (Nat.mul_lt_mul_of_pos_right small (pow_pos pos _)).le
          _ = K^(2^(i+1)) := by rw [pow_succ 2 i, pow_mul, pow_two]
  obtain ⟨Y, sub, cardY, bound⟩ := grow X.card le_rfl
  have eq : Y = X := Finset.eq_of_subset_of_card_le sub cardY.ge
  rw [eq] at bound
  exact bound

lemma lastHeight (B V u P T h l Z : ℕ) (hb : 0 < B) (hv : V ≤ B) (hu : 2 ≤ u)
    (hp : 0 < P) (ht : T ≤ P) (hh : h ≤ 1)
    (hz : Z+l=2*u*P*((B*(u*T)+V*h-V*l)/(B*(u*T)-V*(2*u*P)))+h) :
    3*Z ≤ 16*B*u^2*P^2 := by
  have up : 0 < u := by omega
  have one : 1 ≤ u*P := Nat.mul_pos up hp
  have large : B ≤ B*(u*P) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left B one
  have cut : (B*(u*T)+V*h-V*l)/(B*(u*T)-V*(2*u*P)) ≤ 2*(B*(u*P)) := by
    calc
      _ ≤ B*(u*T)+V*h := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      _ ≤ B*(u*P)+B*1 := Nat.add_le_add
        (Nat.mul_le_mul_left B (Nat.mul_le_mul_left u ht)) (Nat.mul_le_mul hv hh)
      _ ≤ 2*(B*(u*P)) := by rw [Nat.mul_one]; omega
  have pos : 0 < B*u^2*P^2 := by
    rw [pow_two, pow_two]
    exact Nat.mul_pos (Nat.mul_pos hb (Nat.mul_pos up up)) (Nat.mul_pos hp hp)
  have zle : Z ≤ Z+l := by omega
  rw [hz] at zle
  have bound := zle.trans (Nat.add_le_add (Nat.mul_le_mul_left (2*u*P) cut) hh)
  rw [show 2*u*P*(2*(B*(u*P))) = 4*(B*u^2*P^2) by ring] at bound
  rw [show 16*B*u^2*P^2 = 16*(B*u^2*P^2) by ring]
  omega

lemma logHeight (B V u P a Z : ℕ) (hb : 0 < B) (hv : V ≤ B) (hV : 0 < V)
    (hu : 2 ≤ u) (hu2 : 2 ∣ u) (hd : u*2^(a+1) ∣ V)
    (hp : ((a+2)*B)*P ≤ ((a+2)*B)^(2^a))
    (hz : 3*Z ≤ 16*B*u^2*P^2) :
    3*Z < 2 ^ ((12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)) := by
  let l := Nat.log 2 B
  let n : ℕ := 2^(V.factorization 2 - 2)
  have hn : 0 < n := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le (V.factorization 2 - 2))
  have ub : u ≤ B :=
    (Nat.le_of_dvd hV (dvd_trans (dvd_mul_right u (2^(a+1))) hd)).trans hv
  have av : 2^(a+1) ≤ V := by
    have h := Nat.mul_le_mul_right (2^(a+1)) (show 1 ≤ u by omega)
    rw [one_mul] at h
    exact h.trans (Nat.le_of_dvd hV hd)
  have ab : a+2 ≤ B := by
    have h : a+1 < 2^(a+1) := Nat.lt_two_pow_self
    exact (Nat.succ_le_of_lt h).trans (av.trans hv)
  have an : 2^a ≤ n := by
    have d : 2^(a+2) ∣ V := by
      rw [pow_succ' 2 (a+1)]
      exact (Nat.mul_dvd_mul_right hu2 _).trans hd
    have le := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hV)).mp d
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have bl : B ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two B).le
  have cp : 0 < (a+2)*B := Nat.mul_pos (by omega) hb
  have pl : P ≤ 2^((l+1)*2*n) := by
    calc
      P ≤ ((a+2)*B)*P := by
        simpa only [one_mul] using Nat.mul_le_mul_right P (show 1 ≤ (a+2)*B from cp)
      _ ≤ ((a+2)*B)^(2^a) := hp
      _ ≤ ((a+2)*B)^n := Nat.pow_le_pow_right cp an
      _ ≤ ((2^(l+1))^2)^n := Nat.pow_le_pow_left (by
        rw [pow_two]
        exact Nat.mul_le_mul (ab.trans bl) bl) _
      _ = _ := by rw [pow_mul 2 ((l+1)*2) n, pow_mul 2 (l+1) 2]
  let t := 4+(l+1)+(l+1)*2
  have ht : t + (l+1)*2*n*2 < (12+8*l)*n := by
    have ht' := Nat.mul_le_mul_left t (show 1 ≤ n from hn)
    rw [mul_one] at ht'
    calc
      _ ≤ t*n + (l+1)*2*n*2 := Nat.add_le_add ht' (Nat.le_refl _)
      _ = (t + (l+1)*2*2)*n := by
        ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by unfold t; omega) hn
  calc
    3*Z ≤ 16*B*u^2*P^2 := hz
    _ ≤ 16*2^(l+1)*(2^(l+1))^2*(2^((l+1)*2*n))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 bl)
        (Nat.pow_le_pow_left (ub.trans bl) 2)) (Nat.pow_le_pow_left pl 2)
    _ = 2^(t+(l+1)*2*n*2) := by
      unfold t
      rw [show (16 : ℕ) = 2^4 by decide, ← pow_mul, ← pow_mul,
        ← pow_add, ← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right Nat.one_lt_two ht

-- Retain just the linear term in the increment z, modulo z squared.
theorem linear_term (x z n : ℕ) :
    (x+z)^(n+1) ≡ x^(n+1) + z*((n+1)*x^n) [MOD z*z] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    have base : x+z ≡ x [MOD z] := by
      simpa only [Nat.add_zero] using (Nat.modulus_modEq_zero (n := z)).add_left x
    calc
      (x+z)^((n+1)+1) = (x+z)^(n+1)*x + (x+z)^(n+1)*z := by
        rw [Nat.pow_succ (x+z) (n+1), Nat.mul_add]
      _ ≡ (x^(n+1) + z*((n+1)*x^n))*x + x^(n+1)*z [MOD z*z] :=
        (ih.mul_right x).add ((base.pow (n+1)).mul_right' z)
      _ = x^((n+1)+1) + z*(((n+1)+1)*x^(n+1)) := by
        rw [Nat.add_mul (x^(n+1)) (z*((n+1)*x^n)) x, Nat.pow_succ x (n+1),
          Nat.succ_mul (n+1) (x^(n+1)), Nat.mul_add z, Nat.pow_succ x n]
        ac_rfl

theorem shifted (x : ℕ) {z d : ℕ} (hd : d ∣ z) :
    (x+z)^d ≡ x^d [MOD z*d] := by
  cases d with
  | zero => simp [Nat.ModEq]
  | succ n =>
    have h := (linear_term x z n).of_dvd (Nat.mul_dvd_mul_left z hd)
    have term : z*((n+1)*x^n) ≡ 0 [MOD z*(n+1)] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left z (Nat.dvd_mul_right (n+1) (x^n)))
    apply h.trans
    simpa only [Nat.add_zero] using term.add_left (x^(n+1))

theorem lift_factor {x y a d : ℕ} (h : x ≡ y [MOD a]) (hd : d ∣ a) :
    x^d ≡ y^d [MOD a*d] := by
  have ordered {u v : ℕ} (le : u ≤ v) (eq : u ≡ v [MOD a]) :
      v^d ≡ u^d [MOD a*d] := by
    have step := (shifted u (hd.trans eq.dvd')).of_dvd (Nat.mul_dvd_mul_right eq.dvd' d)
    rw [Nat.add_sub_of_le le] at step
    exact step
  rcases Nat.le_total x y with le|le
  · exact (ordered le h).symm
  · exact ordered le h.symm

theorem lift_power {x y q m : ℕ} (hm : 1 ≤ m) (h : x ≡ y [MOD q^(m+1)]) :
    x^(q^(m-1)) ≡ y^(q^(m-1)) [MOD q^(2*m)] := by
  have hd : q^(m-1) ∣ q^(m+1) := Nat.pow_dvd_pow q (by omega)
  have step := lift_factor h hd
  rw [← Nat.pow_add, show m+1+(m-1) = 2*m by omega] at step
  exact step

theorem lift_multiple {x y q m e : ℕ} (hm : 1 ≤ m) (h : x ≡ y [MOD q^(m+1)])
    (he : q^(m-1) ∣ e) : x^e ≡ y^e [MOD q^(2*m)] := by
  obtain ⟨k,rfl⟩ := he
  rw [Nat.pow_mul x, Nat.pow_mul y]
  exact (lift_power hm h).pow k

-- The two signs of 3Z=J±2 have the same square modulo every divisor.
theorem square {M J : ℕ} (h : J ≡ 2 [MOD M] ∨ J+2 ≡ 0 [MOD M]) :
    J^2 ≡ 2^2 [MOD M] := by
  rcases h with h | h
  · exact h.pow 2
  have a := h.mul_right J
  have b := h.mul_left 2
  rw [Nat.add_mul, Nat.zero_mul] at a
  rw [Nat.mul_add, Nat.mul_zero, Nat.add_comm (2*J)] at b
  rw [pow_two,pow_two]
  exact Nat.ModEq.add_right_cancel' (2*J) (a.trans b.symm)

-- Bounded coefficients for the powers of two factors add modulo M.
theorem product {E M R S x y : ℕ} (a : (∃ c a b : ℕ, x^E ≡ 1 + M*c [MOD M*M] ∧ c+b ≡ a [MOD M] ∧ a ≤ R ∧ b ≤ R)) (b : (∃ c a b : ℕ, y^E ≡ 1 + M*c [MOD M*M] ∧ c+b ≡ a [MOD M] ∧ a ≤ S ∧ b ≤ S)) :
    (∃ c a b : ℕ, (x*y)^E ≡ 1 + M*c [MOD M*M] ∧ c+b ≡ a [MOD M] ∧ a ≤ R+S ∧ b ≤ R+S) := by
  obtain ⟨c,u,v,A,B,U,V⟩ := a
  obtain ⟨d,w,z,C,D,W,Z⟩ := b
  refine ⟨c+d,u+w,v+z,?_,?_,Nat.add_le_add U W,Nat.add_le_add V Z⟩
  · rw [mul_pow]
    apply (A.mul C).trans
    rw [show (1+M*c)*(1+M*d) = M*M*(c*d)+(1+M*(c+d)) by ring]
    exact Nat.ModEq.modulus_mul_add
  · rw [show c+d+(v+z)=c+v+(d+z) by omega]
    exact B.add D

theorem count {E M R t n : ℕ} (ht : 0 < t) (size : t < 2^n)
    (support : ∀ p : ℕ, p.Prime → p ∣ t →
      (∃ c a b : ℕ, p^E ≡ 1 + M*c [MOD M*M] ∧ c+b ≡ a [MOD M] ∧ a ≤ R ∧ b ≤ R)) :
    (∃ c a b : ℕ, t^E ≡ 1 + M*c [MOD M*M] ∧ c+b ≡ a [MOD M] ∧ a ≤ n*R ∧ b ≤ n*R) := by
  induction n generalizing t with
  | zero => simp at size; omega
  | succ n ih =>
    by_cases one : t=1
    · subst t
      exact ⟨0,0,0,by simp [Nat.ModEq],by rfl,by omega,by omega⟩
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨u,rfl⟩ := d
    have low : 0 < u := Nat.pos_of_mul_pos_left ht
    have small : u < 2^n := by
      rw [pow_succ'] at size
      exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right u hp.two_le).trans_lt size)
    rw [Nat.succ_mul, Nat.add_comm]
    exact product (support p hp (dvd_mul_right _ _))
      (ih low small (fun a ha h => support a ha (h.trans (dvd_mul_left _ _))))

-- T may be either of the two integers at distance two.
theorem limit {q m n T J R y e : ℕ}
    (pq : 0 < q) (hm : 1 ≤ m) (he : q^(m-1) ∣ e)
    (pos : 0 < T) (size : T < 2^n)
    (support : ∀ p : ℕ, p.Prime → p ∣ T →
      (∃ c a b : ℕ, p^(2*e) ≡ 1 + q^m*c [MOD q^m*q^m] ∧ c+b ≡ a [MOD q^m] ∧ a ≤ R ∧ b ≤ R))
    (target : 2^(2*e) ≡ 1 + q^m*y [MOD q^m*q^m])
    (left : n*R < y) (right : y+n*R < q^m)
    (sign : T = J+2 ∨ J = T+2) :
    ¬ q^(m+1) ∣ J := by
  intro div
  have base : J ≡ 0 [MOD q^(m+1)] := Nat.modEq_zero_iff_dvd.mpr div
  have hit : T ≡ 2 [MOD q^(m+1)] ∨ T+2 ≡ 0 [MOD q^(m+1)] := by
    rcases sign with a|a
    · left; rw [a]; simpa only [zero_add] using base.add_right 2
    · right; rw [← a]; exact base
  have eq := lift_multiple hm (square hit) he
  rw [← pow_mul, ← pow_mul, two_mul m, pow_add] at eq
  obtain ⟨c,a,b,C,B,U,V⟩ := count pos size support
  have same := target.symm.trans (eq.symm.trans C)
  have f : y ≡ c [MOD q^m] :=
    Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt (Nat.pow_pos pq))
      (Nat.ModEq.add_left_cancel' 1 same)
  have z : y+b ≡ a [MOD q^m] := (f.add_right b).trans B
  have le := z.le_of_lt_add (by omega)
  omega

lemma largePrime (y r : ℕ) (hcard : y.primeFactors.card=22)
    (hr : ∀ q ∈ y.primeFactors, q ≤ r) (ho : ¬ 2 ∣ y) : 41 ≤ r := by
  by_contra small
  have sub : y.primeFactors ⊆ (Finset.range 20).image (fun i : ℕ => 2*i+1) := by
    intro q hq
    have bound := hr q hq
    have odd : ¬ 2 ∣ q := fun d => ho (d.trans (Nat.dvd_of_mem_primeFactors hq))
    refine Finset.mem_image.mpr ⟨q/2, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range, hcard] at le
  exact (by decide : ¬ (22 : ℕ) ≤ 20) le

open Nat Finset in
lemma minEight (J D r : ℕ) (hj : 4797 < J) (hc : Nat.Coprime J 6)
    (hd : 2 ∣ D) (hs : D ≤ J+3) (he : D.totient = J.totient)
    (hr : r ∈ J.primeFactors) (hb : 41 ≤ r) : 8 ≤ J.primeFactors.card := by
  by_contra! hsmall
  let A := J.primeFactors.erase r
  let F : Finset ℕ := {5,7,11,13,17,19}
  have size : A.card ≤ F.card := by
    have h := Finset.card_erase_add_one hr
    unfold A
    rw [show F.card = 6 by decide]
    omega
  have cmp := OMA.R_oeis_a318988_R2_H3_R1.exchange
    (fun p => p) (fun p => p-1) A F size (fun p _ => Nat.sub_le _ _) (by
      intro q hq hn p hp _
      have qj : q ∈ J.primeFactors := mem_of_mem_erase hq
      have qp := Nat.prime_of_mem_primeFactors qj
      have nq : ¬ q ∣ 6 := by
        intro hq6
        have g := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors qj) hq6
        rw [hc.gcd_eq_one] at g
        exact qp.not_dvd_one g
      have high : 19 < q := by
        by_contra! leq
        have tbl : ∀ i : Fin 20, i.val.Prime → ¬ i.val ∣ 6 → i.val ∈ F := by decide
        exact hn (tbl ⟨q, by omega⟩ qp nq)
      have small : 0 < p ∧ p ≤ 19 := by simp [F] at hp; omega
      have cross : q*(p-1)+q = (q-1)*p+p := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (p-1).succ = p by omega, show (q-1).succ = q by omega]
      omega)
  let B := ∏ t ∈ A, t
  let V := ∏ t ∈ A, (t-1)
  have ratio : 20*B ≤ 39*V := by
    rw [show (∏ t ∈ F, (t-1)) = 829440 by decide,
      show (∏ t ∈ F, t) = 1616615 by decide] at cmp
    change B * 829440 ≤ V * 1616615 at cmp
    omega
  have bound : 800*(∏ t ∈ J.primeFactors, t) ≤
      1599*(∏ t ∈ J.primeFactors, (t-1)) := by
    rw [← mul_prod_erase J.primeFactors (fun t => t) hr,
        ← mul_prod_erase J.primeFactors (fun t => t-1) hr]
    change 800*(r*B) ≤ 1599*((r-1)*V)
    calc
      _ = (40*r)*(20*B) := by ring
      _ ≤ (41*(r-1))*(39*V) := Nat.mul_le_mul (by omega) ratio
      _ = _ := by ring
  have mul := Nat.mul_le_mul_left (J / ∏ t ∈ J.primeFactors, t) bound
  rw [mul_left_comm _ 800, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd J),
      mul_left_comm _ 1599, ← Nat.totient_eq_div_primeFactors_mul] at mul
  have ev := OMA.R_oeis_a318988_R2_H3_R1.even_bound D hd
  rw [he] at ev
  omega

lemma capProd (J : ℕ) (f : ℕ → ℕ) (hj : J ≠ 0)
    (h : ∀ q ∈ J.primeFactors, ¬ q^(f q + 1) ∣ J) :
    J ∣ ∏ q ∈ J.primeFactors, q^(f q) := by
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hj]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => pow_dvd_pow q ?_
  apply le_of_not_gt
  intro lt
  exact h q hq (((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hj).mpr lt)

-- Combine independent bounds. A prime with no certificate can retain
-- its actual exponent, for example the exceptional largest prime of J.
lemma capPair {T W n : ℕ} (ht : 0 < T) (hw : W ≠ 0)
    (sign : T = W+2 ∨ W = T+2) (sz : T < 2^n) (f : ℕ → ℕ)
    (cert : ∀ q ∈ W.primeFactors, let m := f q
        W.factorization q ≤ m ∨
        ∃ e R y : ℕ, 1 ≤ m ∧ q^(m-1) ∣ e ∧
          (∀ p : ℕ, p.Prime → p ∣ T →
            ∃ c a b : ℕ, p^(2*e) ≡ 1+q^m*c [MOD q^m*q^m] ∧
              c+b ≡ a [MOD q^m] ∧ a≤R ∧ b≤R) ∧
          2^(2*e) ≡ 1+q^m*y [MOD q^m*q^m] ∧ n*R < y ∧ y+n*R < q^m) :
    W ∣ ∏ q ∈ W.primeFactors, q^(f q) := by
  refine capProd W f hw ?_
  intro q hq
  have pq := Nat.prime_of_mem_primeFactors hq
  rcases cert q hq with le | ⟨e,R,y,hm,he,pr,t,l,r⟩
  · intro d
    have := (pq.pow_dvd_iff_le_factorization hw).mp d
    exact Nat.not_succ_le_self (f q) (this.trans le)
  · exact limit pq.pos hm he ht sz pr t l r sign

-- A support of size 14 for Z forces exactly eight primes in J.
def H1 : Prop :=
  ∀ C : Finset ℕ, C.card = 14 → (∀ q ∈ C, q.Prime ∧ 2<q ∧ q≤239) →
    let B := ∏ p ∈ C, p
    let V := ∏ p ∈ C, (p-1)
  ∀ Z : ℕ, C = Z.primeFactors → 3 ∣ Z →
    3*Z < 2 ^ ((12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)) →
  ∀ k E D J r : ℕ, 1268393623316648≤k → k%4=0 →
    ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)) →
    E.totient=Z.totient → D.totient=J.totient →
    J.primeFactors.card=8 → r ∈ J.primeFactors → ¬ r∣Z →
    let y := Z*J
    y.primeFactors.card=22 → (∀ q ∈ y.primeFactors, q≤r) →
    (∀ q ∈ y.primeFactors.erase r, q≤239) →
    (4096≤r → ∀ q ∈ y.primeFactors.erase r, q≤113) →
    (∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣E*D) →
    (∀ p : ℕ, p.Prime → 2<p → p∣E*D → 229≤p) →
    (∀ T W : ℕ, (T=3*Z ∧ W=J ∨ T=J ∧ W=3*Z) →
      ∀ n : ℕ, T < 2^n → ∀ f : ℕ → ℕ,
      (∀ q ∈ W.primeFactors, let m := f q
        W.factorization q ≤ m ∨
        ∃ e R y : ℕ, 1 ≤ m ∧ q^(m-1) ∣ e ∧
          (∀ p : ℕ, p.Prime → p ∣ T →
            ∃ c a b : ℕ, p^(2*e) ≡ 1+q^m*c [MOD q^m*q^m] ∧
              c+b ≡ a [MOD q^m] ∧ a≤R ∧ b≤R) ∧
          2^(2*e) ≡ 1+q^m*y [MOD q^m*q^m] ∧ n*R < y ∧ y+n*R < q^m) →
      W ∣ ∏ q ∈ W.primeFactors, q^(f q)) → False

-- With fewer primes in Z the second side has at least nine.
def H2 : Prop :=
  ∀ C : Finset ℕ, C.card ≤ 13 → (∀ q ∈ C, q.Prime ∧ 2<q ∧ q≤239) →
    let B := ∏ p ∈ C, p
    let V := ∏ p ∈ C, (p-1)
  ∀ Z : ℕ, C = Z.primeFactors → 3 ∣ Z →
    3*Z < 2 ^ ((12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)) →
  ∀ k E D J r : ℕ, 1268393623316648≤k → k%4=0 →
    ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)) →
    E.totient=Z.totient → D.totient=J.totient →
    9 ≤ J.primeFactors.card → r ∈ J.primeFactors → ¬ r∣Z →
    let y := Z*J
    y.primeFactors.card=22 → (∀ q ∈ y.primeFactors, q≤r) →
    (∀ q ∈ y.primeFactors.erase r, q≤239) →
    (4096≤r → ∀ q ∈ y.primeFactors.erase r, q≤113) →
    (∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣E*D) →
    (∀ p : ℕ, p.Prime → 2<p → p∣E*D → 229≤p) →
    (∀ T W : ℕ, (T=3*Z ∧ W=J ∨ T=J ∧ W=3*Z) →
      ∀ n : ℕ, T < 2^n → ∀ f : ℕ → ℕ,
      (∀ q ∈ W.primeFactors, let m := f q
        W.factorization q ≤ m ∨
        ∃ e R y : ℕ, 1 ≤ m ∧ q^(m-1) ∣ e ∧
          (∀ p : ℕ, p.Prime → p ∣ T →
            ∃ c a b : ℕ, p^(2*e) ≡ 1+q^m*c [MOD q^m*q^m] ∧
              c+b ≡ a [MOD q^m] ∧ a≤R ∧ b≤R) ∧
          2^(2*e) ≡ 1+q^m*y [MOD q^m*q^m] ∧ n*R < y ∧ y+n*R < q^m) →
      W ∣ ∏ q ∈ W.primeFactors, q^(f q)) → False

lemma finishPair (one : H1) (two : H2)
    (C : Finset ℕ) (cp : ∀ q ∈ C, q.Prime ∧ 2<q ∧ q≤239)
    (Z k E D J r : ℕ) (cz : C = Z.primeFactors)
    (height : 3*Z < 2 ^ ((12+8*Nat.log 2 (∏ p ∈ C, p))*
      2^((∏ p ∈ C, (p-1)).factorization 2 - 2)))
    (miss : ¬ r∣Z) (big : 1268393623316648≤k) (div : k%4=0)
    (lay : ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)))
    (et : E.totient=Z.totient) (dt : D.totient=J.totient)
    (three : 3∣Z*J) (hc : (Z*J).primeFactors.card=22)
    (hr : r ∈ (Z*J).primeFactors) (top : ∀ q ∈ (Z*J).primeFactors, q≤r)
    (small : ∀ q ∈ (Z*J).primeFactors.erase r, q≤239)
    (tight : 4096≤r → ∀ q ∈ (Z*J).primeFactors.erase r, q≤113)
    (sq : ∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣E*D)
    (low : ∀ p : ℕ, p.Prime → 2<p → p∣E*D → 229≤p) : False := by
  obtain ⟨_,ev,gap,co,_⟩ :=
    OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1.translate big div lay et dt
  have large := largePrime (Z*J) r hc top (by omega)
  have basics : 4797 < J ∧ ¬ 2 ∣ J ∧ ¬ 3 ∣ J ∧ 2 ∣ D ∧ D ≤ J+3 ∧
      0 < 3*Z ∧ (3*Z=J+2 ∨ J=3*Z+2) := by
    rcases lay with h|h <;> omega
  obtain ⟨hj,odd,nd,evenD,closeD,pos,sign⟩ := basics
  have rp := Nat.prime_of_mem_primeFactors hr
  have rj := rp.mem_primeFactors
    ((rp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr)).resolve_left miss) (by omega)
  have six : J.Coprime 6 := by
    change J.Coprime (2*3)
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm,
       (Nat.prime_three.coprime_iff_not_dvd.mpr nd).symm⟩
  have eight := minEight J D r hj six evenD closeD dt rj large
  have th := (Nat.prime_three.dvd_mul.mp three).resolve_right nd
  have size := hc
  rw [co.primeFactors_mul, Finset.card_union_of_disjoint co.disjoint_primeFactors,
    ← cz] at size
  by_cases eq : J.primeFactors.card=8
  · apply one C (by omega) cp Z cz th height k E D J r big div lay et dt eq rj miss
      hc top small tight sq low
    rintro T W (⟨rfl,rfl⟩|⟨rfl,rfl⟩) n sz f
    · exact capPair pos (by omega) sign sz f
    · exact capPair (by omega) (by omega) (Or.symm sign) sz f
  · apply two C (by omega) cp Z cz th height k E D J r big div lay et dt (by omega) rj miss
      hc top small tight sq low
    rintro T W (⟨rfl,rfl⟩|⟨rfl,rfl⟩) n sz f
    · exact capPair pos (by omega) sign sz f
    · exact capPair (by omega) (by omega) (Or.symm sign) sz f

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro one two C _ cp B V u X hu hu2 _ hx hd _ pref l h orient
    A M G N _ _ b _ _ _ E k Z J D r cz hz miss big div lay et dt
    x y three hc hr top small tight sq low
  have hb : 0 < B := Finset.prod_pos fun q hq => (cp q hq).1.pos
  have hv : V ≤ B := Finset.prod_le_prod' fun q _ => Nat.sub_le q 1
  have vp : 0 < V := Finset.prod_pos fun q hq => Nat.sub_pos_of_lt
    (Nat.lt_trans (by decide : 1 < 2) (cp q hq).2.1)
  have pp : 0 < ∏ t ∈ X, t := Finset.prod_pos fun q hq => (hx q hq).1.pos
  have ht : (∏ t ∈ X, (t-1)) ≤ ∏ t ∈ X, t :=
    Finset.prod_le_prod' fun q _ => Nat.sub_le q 1
  have bound := lastHeight B V u _ _ h l Z hb hv hu pp ht (by omega) hz
  have height := logHeight B V u _ X.card Z hb hv vp hu hu2 hd
    (prefixHeight B V X hb pref) bound
  exact finishPair one two C cp Z k E D J r cz height miss big div lay et dt
    three hc hr top small tight sq low

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
